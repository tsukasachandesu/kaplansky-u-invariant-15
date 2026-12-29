import H4Eq8EigenSystem

/-! # The projective row of the blowup transforms by its equation weights

Cancel the pivot only over a field point off the centre, never on the exceptional locus.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Desingularization.Blowup
open H4.LM H4.LM.Segre H4.LM.ProjectiveBaseChange H4.LM.ProjectiveIdeal
namespace H4.LM.Corrected.Pencil.Diagonal
open Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
attribute [local instance] MvPolynomial.gradedAlgebra
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y T : Scheme.{0}} {q : X ⟶ Spec (.of k)}
    {I : X.IdealSheafData} {u : k} {E : Equations q I}
    {w : Fin (E.m+1) → ℤ} {c : Fin (E.n+1) → ℤ}
    (hu : u ≠ 0) (hw : ∀ l, (E.p l).IsWeightedHomogeneous w (c l))

include hu hw in
theorem shifted_val (r : T ⟶ Spec (.of k)) {i : Fin (E.m+1)} (a : T ⟶ Spec (.of (RingAt k i)))
    (hr : a ≫ₘ chart k i ≫ₘ projectiveMap k E.m = r) (l : Fin (E.n+1)) :
    E.val (shifted u w r a) l = read r (u ^ (c l - E.d • w i)) * E.val a l := by
  let := (read r).toAlgebra
  have e := eval_scaled ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (E.homogeneous l))
    (hw l) hu (coord a) (w i) 1
  simp only [pow_one, Algebra.smul_def] at e
  unfold Equations.val
  rw [read_dehom _ r (shifted_base ..), read_dehom a r hr]
  simp_rw [show coord (shifted u w r a) = _ from funext (shifted_coord u w r a)]
  exact e

include hu hw in
theorem shifted_relation (r : T ⟶ Spec (.of k)) {i : Fin (E.m+1)} (a : T ⟶ Spec (.of (RingAt k i)))
    (hr : a ≫ₘ chart k i ≫ₘ projectiveMap k E.m = r) {l : Fin (E.n+1)}
    (b : T ⟶ Spec (.of (RingAt k l))) (hb : ∀ t, E.val a t = E.val a l * coord b t)
    (t : Fin (E.n+1)) : E.val (shifted u w r a) t =
      E.val (shifted u w r a) l * coord (shifted u c r b) t := by
  rw [shifted_val hu hw r a hr, shifted_val hu hw r a hr, shifted_coord, hb t,
    show c t - E.d • w i = c l - E.d • w i + (c t - c l) by abel, zpow_add₀ hu, map_mul]
  ring

include hu hw in
theorem acts_of_proportional [IsIntegral Y] {π : Y ⟶ X} {v : Y ⟶ projectiveSpace k E.n}
    (hv : v ≫ₘ projectiveMap k E.n = π ≫ₘ q) (prop : E.Proportional π v)
    {σ : X ⟶ X} {τ : Y ⟶ Y} (hs : σ ≫ₘ q = q) (he : τ ≫ₘ π = π ≫ₘ σ)
    (h : Acts u w q σ E.j) (off : π (genericPoint Y) ∉ I.support) :
    Acts u c (π ≫ₘ q) τ v := by
  refine acts_of_generic u c hu _ τ ?_ v hv ?_
  · rw [← Category.assoc, he, Category.assoc, hs]
  intro K _ x hx
  obtain ⟨i,a,ha⟩ := point_chart (x ≫ₘ π ≫ₘ E.j)
  obtain ⟨l,b,hb⟩ := point_chart (x ≫ₘ v)
  obtain ⟨j,b',hb'⟩ := point_chart (x ≫ₘ τ ≫ₘ v)
  refine ⟨l,b,hb,?_⟩
  let r := x ≫ₘ π ≫ₘ q
  have ar : a ≫ₘ chart k i ≫ₘ projectiveMap k E.m = r := by
    rw [← Category.assoc, ← ha, Category.assoc, Category.assoc, E.overBase]
  have base := h (x ≫ₘ π) a (by rw [Category.assoc, ha])
  have moved : (x ≫ₘ τ) ≫ₘ π ≫ₘ E.j = shifted u w r a ≫ₘ chart k i := by
    rw [Category.assoc, ← Category.assoc τ, he, Category.assoc, ← Category.assoc x π, base,
      Category.assoc x π]
  have rel := prop x a ha b hb
  have rel' := prop (x ≫ₘ τ) (shifted u w r a) moved b' (by rw [Category.assoc, hb'])
  have unit : IsUnit (E.val a l) := by
    have top := comap_eq_top_of_notMem_support (x ≫ₘ π) I (by
      intro t; rw [Scheme.Hom.comp_apply, hx]; exact off)
    have eq := E.pivot (x ≫ₘ π) a (by rw [Category.assoc, ha]) b rel
    rw [top] at eq
    exact Ideal.span_singleton_eq_top.mp eq.symm
  have pivot : IsUnit (E.val (shifted u w r a) l) := by
    rw [shifted_val hu hw r a ar]
    exact ((isUnit_iff_ne_zero.mpr (zpow_ne_zero _ hu)).map (read r)).mul unit
  rw [hb']
  symm
  apply chart_eq
  · rw [shifted_base, ← Category.assoc b', ← hb', Category.assoc, Category.assoc, hv,
      ← Category.assoc τ, he, Category.assoc π, hs]
  intro t
  apply pivot.mul_left_cancel
  rw [← mul_assoc, ← shifted_relation hu hw r a ar b rel t,
    ← shifted_relation hu hw r a ar b rel j, rel' t]

#print axioms shifted_val
#print axioms shifted_relation
#print axioms acts_of_proportional
end H4.LM.Corrected.Pencil.Diagonal
end
