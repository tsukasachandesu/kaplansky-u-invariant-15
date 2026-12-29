import H4TowerPlanePush

/-! # 二つの束の第一次補正を基本類だけで比較する
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
/-- 基本類一つで比較した後、作用の可換性で Newton 和に拡張する。 -/
theorem t_on {V : Type} [AddCommGroup V] (a b : ℕ → AddMonoid.End V)
    (cross : ∀ i j, Commute (a i) (b j)) (bb : ∀ i j, Commute (b i) (b j))
    (v : V) (h : ∀ i, a i v = b i v) : Todd.t a v = Todd.t b v := by
  have swap (i j : ℕ) (x : V) : a i (b j x) = b j (a i x) :=
    DFunLike.congr_fun (cross i j).eq x
  have pair (i j : ℕ) : a i (a j v) = b i (b j v) := by
    rw [h j,swap,h i]
    exact DFunLike.congr_fun (bb j i).eq v
  have cube : a 1 (a 1 (a 1 v)) = b 1 (b 1 (b 1 v)) := by rw [pair,swap,swap,h]
  change -(a 1 (a 1 (a 1 v)) - (3:AddMonoid.End V) (a 1 (a 2 v)) +
    (3:AddMonoid.End V) (a 3 v)) = -(b 1 (b 1 (b 1 v)) - (3:AddMonoid.End V) (b 1 (b 2 v)) +
    (3:AddMonoid.End V) (b 3 v))
  rw [cube,pair,h]

variable {p : X ⟶ Spec (.of k)} [Smooth p] [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X]
    (A D : Source p) [Smooth A.f] [GeometricallyIntegral A.f]
    [Smooth D.f] [GeometricallyIntegral D.f]
    (H : Line A.Y) (G : Line D.Y) (j : D.Y ⟶ A.Y) [IsClosedImmersion j]
    (eq : CategoryStruct.comp j A.f = D.f)
    (hc : Nonempty (Cycles.Frames.FrameChange (frames G) (frames (H.pull j))))
    {r : ℕ} (ca : Fiber.Charts p A.f (frames H) (r+7))
    (cd : Fiber.Charts p D.f (frames G) r)
include ca cd eq hc in
theorem orthogonal_moments {L : Line A.Y} {x z : Family A.Y 7}
    (hx : ∀ i, L.IsSection (x i)) (gx : Spans x)
    (hz : ∀ i, (H.tensor L).IsSection (z i))
    (orth : Polar.form x z = 0) (outside : ∀ t, t ∉ Set.range j → ∃ i, IsUnit (z i t))
    (i : ℕ) :
    seriesAt 2 A H (r+7) i (prime 2 (genericPoint X)) =
    seriesAt 2 D G r i (prime 2 (genericPoint X)) := by
  have := source_noetherian p A
  let U : A.Y.Opens := ⟨(Set.range j)ᶜ,j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hd : prime 2 (genericPoint A.Y) ∈ degree A.Y 2 0 := by
    refine ⟨_,single_hom ?_,rfl⟩
    rw [Nat.cast_zero,Order.coheight_eq_zero]
    exact fun _ _ => genericPoint_specializes _
  have z0 := seven_open A.qp hx gx hz orth U outside (prime 2 (genericPoint A.Y))
  apply moments_seven A D H G j eq hc ca cd _ i
  refine at_one (p:=CategoryStruct.comp A.f p) (Two.Ground.Split.hyper_degree A H 2 7 hd) U z0
    _ (generic_seven A D H G j ca cd) ?_
  intro t ht
  have mem : t ∈ Set.range j := Classical.byContradiction fun h => ht h
  obtain ⟨v,rfl⟩ := mem
  exact (genericPoint_specializes v).map j.continuous

include ca cd eq hc in
theorem orthogonal_t {L : Line A.Y} {x z : Family A.Y 7}
    (hx : ∀ i, L.IsSection (x i)) (gx : Spans x)
    (hz : ∀ i, (H.tensor L).IsSection (z i))
    (orth : Polar.form x z = 0) (outside : ∀ t, t ∉ Set.range j → ∃ i, IsUnit (z i t)) :
    Todd.t (seriesAt 2 A H (r+7)) (prime 2 (genericPoint X)) =
    Todd.t (seriesAt 2 D G r) (prime 2 (genericPoint X)) :=
  t_on _ _ (series_commute_at 2 _ _ _ _ _ _) (series_commute_at 2 _ _ _ _ _ _) _
    (orthogonal_moments A D H G j eq hc ca cd hx gx hz orth outside)

#print axioms t_on
#print axioms orthogonal_moments
#print axioms orthogonal_t
end H4.Stacks433.Plane
end
