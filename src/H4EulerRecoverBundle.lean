import H4EulerRecoverSteps

/-!
# 射影束から底の補正群へ戻す

補正付きの超平面作用と相対接束の作用を組み合わせる。
全ての源で使えるよう、底の補正群に値を持つことを順像で測る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.T06
open H4.Generic.Cycles.Diagonal
open H4.Work.FlagProbe
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000

namespace Recovery
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [AlgebraicGeometry.IsNoetherian P] [QuasiCompact p]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

def test (i : ℕ) : Carrier B.Y →+ Carrier P :=
  (Work.T06.send (data p) B).comp (H (c₁ B 8 l) ^ i)

def column (r j : ℕ) : Carrier P →+ Carrier B.Y :=
  (H (c₁ B 8 l) ^ (r-j)).comp
    ((tau ((data p).cap B)).comp (Work.T06.lift (pullB B 8)))

omit [QuasiCompact p] in
theorem test_column (i j r : ℕ) (x : Carrier P) :
    test B l i (column B l r j x) = cuts B l (data p) (i+(r-j)) x := by
  rw [cuts,pow_add]
  rfl

omit [QuasiCompact p] in
omit [AlgebraicGeometry.IsNoetherian P] [Smooth B.f] [GeometricallyIntegral B.f] in
theorem test_shift (i : ℕ) (x : Carrier B.Y) :
    test B l i (timesT x) = timesT (test B l i x) := by
  rw [test,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,H_pow_t]
  exact lift_t _ _

omit [QuasiCompact p] in
theorem column_shift (j r : ℕ) (x : Carrier P) :
    column B l r j (timesT x) = timesT (column B l r j x) := by
  simp only [column,AddMonoidHom.comp_apply,lift_t]
  rw [tau_t,H_pow_t]

omit [QuasiCompact p] in
omit [AlgebraicGeometry.IsNoetherian P] [Smooth B.f] [GeometricallyIntegral B.f] in
theorem test_first (i : ℕ) (x : Carrier B.Y) :
    letI := source_noetherian p B
    (test B l i x).1 = sendAt 8 B ((c₁ B 8 l ^ i) x.1) := by
  have := source_noetherian p B
  change sendAt 8 B (((H (c₁ B 8 l) ^ i) x).1) = _
  rw [H_head]

include c

theorem test_triangular (i j : ℕ) (hi : i ≤ j) (hj : j ≤ r) (x : Carrier P) :
    (test B l i (column B l r j x)).1 = if i = j then x.1 else 0 := by
  have := source_noetherian p B
  rw [test_column]
  change sendAt 8 B (((H (c₁ B 8 l) ^ (i + (r-j))) _).1) = _
  rw [H_head]
  change sendAt 8 B ((c₁ B 8 l ^ (i + (r-j))) (pullB B 8 x.1)) = _
  refine (c.projection B.qp 8 (i+(r-j)) (by omega) x.1).trans ?_
  exact if_congr (by omega) rfl rfl

theorem test_injective (z : Carrier B.Y) (hz : ∀ i, i ≤ r → (test B l i z).1 = 0) :
    z.1 = 0 := by
  apply Projective.ext B l c 8
  intro i hi
  rw [map_zero,map_zero,← test_first]
  exact hz i hi

#print axioms test_column
#print axioms test_triangular
#print axioms test_injective

omit [AlgebraicGeometry.IsNoetherian P] [QuasiCompact p] in
theorem test_local {d : ℤ} {z : Carrier B.Y} (hz : z ∈ localM B d) (i : ℕ) :
    test B l i z ∈ (corrected (H4.Stacks433.B.canonical p)).M (d + i - r) := by
  have t : Corrected.codim B = -(r:ℤ) := by
    have e := Fiber.relative_dim B l c
    unfold A4.RelativeDim at e
    unfold Corrected.codim Source.dim
    omega
  have a := hz (List.replicate i l)
  rw [Work.T06.act,List.map_replicate,List.prod_replicate,t,List.length_replicate,
    show -(r:ℤ) + d + i = d + i - r by omega] at a
  exact a

theorem local_generated {d : ℤ} (N : AddSubgroup (Carrier B.Y))
    (gen : ∀ j, j ≤ r → ∀ x ∈ (corrected (H4.Stacks433.B.canonical p)).M (d - r + j),
      column B l r j x ∈ N)
    {z : Carrier B.Y} (hz : z ∈ localM B d) : z ∈ N := by
  let C := corrected (H4.Stacks433.B.canonical p)
  refine recover r (test B l) (column B l r) (test_triangular B l c) (test_injective B l c)
    (test_shift B l) (fun j => column_shift B l j r)
    (fun j => (C.M (d - r + j)).toAddSubgroup) N ?_ gen z ?_
  · intro i j _ hj x hx
    change test B l i (column B l r j x) ∈ C.M (d - r + i)
    rw [test_column]
    have h := cuts_graded B l c (models p) (i+(r-j)) (d:=d - r + j) (z:=x) hx
    rw [show d - r + j + ↑(i+(r-j) : ℕ) - r = d - r + i by omega] at h
    exact h
  intro i _
  change test B l i z ∈ C.M (d - r + i)
  rw [show d - r + i = d + i - r by omega]
  exact test_local B l c hz i

#print axioms test_local
#print axioms local_generated

end Recovery
end H4.Stacks433.EulerGeometry
end
