import H4EulerSpreadRestriction
import H4EulerFull

/-! # 開制限と六次の超平面作用の交換 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.LM.Bertini H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Perp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 760000
variable {k : Type} [Field k] [CharZero k] {X Y T : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [Smooth p] [AlgebraicGeometry.IsNoetherian X]
    (q : QuasiProjective p) (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]

theorem inverse_natural {A D : Type} [AddCommGroup A] [AddCommGroup D]
    (a : ℕ → AddMonoid.End A) (d : ℕ → AddMonoid.End D)
    (ha : a 0 = 1) (hd : d 0 = 1) (u : A →+ D)
    (hu : ∀ n x, u (a n x) = d n (u x)) {i : ℕ} (hi : i ≤ 6) (x : A) :
    u (Projective.chern a i x) = Projective.chern d i (u x) := by
  rw [← chern_head a ha hi,← chern_head d hd hi]
  exact LM.Moments.chern_natural u a d hu i x

variable {j : T ⟶ X} [IsOpenImmersion j] [AlgebraicGeometry.IsNoetherian T]
    {t : T ⟶ Spec (.of k)} [Smooth t] (q' : QuasiProjective t)
    (D : Source t) [Smooth D.f] [GeometricallyIntegral D.f] {a : D.Y ⟶ B.Y}
    (sq : IsPullback a D.f B.f j) (l : Line B.Y) (L : Line X)
    (c : Fiber.Charts p B.f (frames l) 5)

def topAction (m : ℤ) : AddMonoid.End (CH X m) :=
  ∑ i ∈ Finset.range 7, coeffs B l m 5 i * (-first L q m)^(6-i)

include sq c in
theorem top_open (e : CategoryStruct.comp j p = t) (m : ℤ) (z : CH X m) :
    openChow j m (topAction q B l L m z) =
      topAction q' D (l.pull a) (L.pull j) m (openChow j m z) := by
  have d := c.pull_line sq e
  have coeff (i : ℕ) (hi : i ≤ 6) (x : CH X m) :
      openChow j m (coeffs B l m 5 i x) =
        coeffs D (l.pull a) m 5 i (openChow j m x) :=
    inverse_natural (fun n => momAt m B l (5+n)) (fun n => momAt m D (l.pull a) (5+n))
      (DFunLike.ext _ _ (normalized_at m B l c.fibers).2)
      (DFunLike.ext _ _ (normalized_at m D (l.pull a) d.fibers).2)
      _ (fun n => Spread.moment_open B D sq l m (5+n)) hi x
  have pow (n : ℕ) : openChow j m (((-first L q m)^n) z) =
      ((-first (L.pull j) q' m)^n) (openChow j m z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change openChow j m (-(first L q m (((-first L q m)^n) z))) = _
      rw [map_neg,Spread.first_open j q q',ih]
      rfl
  rw [topAction,topAction,AddMonoidHom.coe_finsetSum,Finset.sum_apply,map_sum,
    AddMonoidHom.coe_finsetSum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change openChow j m (coeffs B l m 5 i (((-first L q m)^(6-i)) z)) = _
  rw [coeff i (by have := Finset.mem_range.mp hi; omega),pow]
  rfl

#print axioms inverse_natural
#print axioms top_open
end H4.Stacks433.Perp
end
