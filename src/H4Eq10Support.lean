import H4Eq10Moments

/-! # 偏極式を閉埋め込みの像に支持させてモーメントを決める -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open Plane

/-- 平面と点に共通の消滅条件。 -/
def Bound {V : Type} [AddCommGroup V] (n : ℕ) (a : AddMonoid.End V) (e : V) :=
  (n = 11 ∧ (a^4) e = 0) ∨ (n = 14 ∧ a e = 0)

theorem Bound.four {V : Type} [AddCommGroup V] {n : ℕ} {a : AddMonoid.End V} {e : V}
    (b : Bound n a e) : (a^4) e = 0 := by
  rcases b with ⟨_,h⟩ | ⟨_,h⟩
  · exact h
  change (a^3) (a e) = _
  rw [h,map_zero]

variable {p : X ⟶ Spec (.of k)} [Smooth p] [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X]
    (A B : Source p) [Smooth A.f] [GeometricallyIntegral A.f]
    [Smooth B.f] [GeometricallyIntegral B.f]
    (H : Line A.Y) (G : Line B.Y) (j : B.Y ⟶ A.Y) [IsClosedImmersion j]
    (eq : j ≫ₘ A.f = B.f)
    (hc : Nonempty (Cycles.Frames.FrameChange (frames G) (frames (H.pull j))))
    {r n : ℕ} (ca : Fiber.Charts p A.f (frames H) (r+n))
    (cb : Fiber.Charts p B.f (frames G) r)
    (q : QuasiProjective p) (L : Line X)

private theorem polar_class (b : Bound n (first L q 8) (prime 8 (genericPoint X))) :
    Polar.pairing (c₁ A 8 (L.pull A.f)) (c₁ A 8 H + c₁ A 8 (L.pull A.f)) n
      (prime 8 (genericPoint A.Y)) =
      ∑ i ∈ Finset.range 4, (c₁ A 8 H ^ (n-i))
        (normal (c₁ A 8 (L.pull A.f)) i (prime 8 (genericPoint A.Y))) := by
  have := source_noetherian p A
  have c := first_commute A.qp 8 (L.pull A.f) H
  have nil (m : ℕ) (h : (first L q 8 ^ m) (prime 8 (genericPoint X)) = 0) :
      (c₁ A 8 (L.pull A.f) ^ m) (prime 8 (genericPoint A.Y)) = 0 := by
    rw [← flatPull_top A.f]
    exact (pull_power 8 A q L m _).symm.trans ((congrArg (pullB A 8) h).trans (map_zero _))
  rcases b with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact polar_eleven _ _ c _ (nil 4 h)
  have ht := nil 1 (by rwa [pow_one])
  rw [pow_one] at ht
  exact polar_point _ _ c _ ht _

include ca cb eq hc in
theorem orthogonal_moments (b : Bound n (first L q 8) (prime 8 (genericPoint X)))
    {x z : Family A.Y n}
    (hx : ∀ i, (L.pull A.f).IsSection (x i)) (gx : Spans x)
    (hz : ∀ i, (H.tensor (L.pull A.f)).IsSection (z i))
    (orth : Polar.form x z = 0) (outside : ∀ t, t ∉ Set.range j → ∃ i, IsUnit (z i t))
    (i : ℕ) :
    seriesAt 8 B G r i (prime 8 (genericPoint X)) =
      whitneySum (seriesAt 8 A H (r+n)) (normal (first L q 8)) i (prime 8 (genericPoint X)) := by
  have := source_noetherian p A
  have hn : 3 ≤ n := by rcases b with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  let U : A.Y.Opens := ⟨(Set.range j)ᶜ,j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hd : prime 8 (genericPoint A.Y) ∈ degree A.Y 8 0 := by
    refine ⟨_,single_hom ?_,rfl⟩
    rw [Nat.cast_zero,Order.coheight_eq_zero]
    exact fun _ _ ↦ genericPoint_specializes _
  refine moments A B H G j eq hc ca cb q L hn ?_ i
  cases n with
  | zero => omega
  | succ n =>
    have z0 := off_zero A.qp hx gx hz orth U outside 8 (prime 8 (genericPoint A.Y))
    rw [first_tensor] at z0
    change openChow U.ι 8 (Polar.pairing (c₁ A 8 (L.pull A.f))
      (c₁ A 8 H + c₁ A 8 (L.pull A.f)) (n+1) (prime 8 (genericPoint A.Y))) = 0 at z0
    rw [polar_class A H q L b] at z0
    refine at_one (p:=A.f ≫ₘ p) ?_ U z0 _ (generic_height A B H G j ca cb) ?_
    · apply AddSubgroup.sum_mem
      intro l hl
      have hl' : l < 4 := Finset.mem_range.mp hl
      have ht := Two.Ground.Split.hyper_degree A (L.pull A.f) 8 l hd
      have hu := Two.Ground.Split.hyper_degree A H 8 (n+1-l)
        ((degree _ _ _).nsmul_mem ht (weight l))
      rwa [show 0+l+(n+1-l) = n+1 by omega] at hu
    intro t ht
    have mem : t ∈ Set.range j := Classical.byContradiction fun h ↦ ht h
    obtain ⟨v,rfl⟩ := mem
    exact (genericPoint_specializes v).map j.continuous

#print axioms orthogonal_moments
end H4.Stacks433.Eq10
end
