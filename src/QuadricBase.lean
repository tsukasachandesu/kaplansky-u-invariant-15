import QuadricProjective

/-!
# The chart morphism is defined over the original field
-/
noncomputable section
namespace Kap15.QuadricCycle.Chart
open MvPolynomial AlgebraicGeometry CategoryTheory
variable {F I : Type} [Field F] [Fintype I]

def constMap (a : I → F) : F →+* Cone a :=
  (Ideal.Quotient.mk (equationIdeal a)).comp C

def zeroMap (a : I → F) : F →+* (pieces a 0) where
  toFun c := ⟨constMap a c, C c, isHomogeneous_C I c, rfl⟩
  map_one' := Subtype.ext (map_one (constMap a))
  map_zero' := Subtype.ext (map_zero (constMap a))
  map_mul' c d := Subtype.ext (map_mul (constMap a) c d)
  map_add' c d := Subtype.ext (map_add (constMap a) c d)

def projectBase (a : I → F) : projective a ⟶ Spec (CommRingCat.of F) :=
  Proj.toSpecZero (pieces a) ≫ Spec.map (CommRingCat.ofHom (zeroMap a))

theorem chart_over_base (a l : I → F) :
    into_projective a l ≫ projectBase a = toBase a l := by
  rw [into_projective,projectBase,←Category.assoc,Proj.fromOfGlobalSections_toSpecZero]
  rw [Category.assoc]
  unfold affine
  erw [←SpecMap_ΓSpecIso_hom (CommRingCat.of (RingOf a l))]
  erw [←Spec.map_comp,←Spec.map_comp]
  unfold toBase
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  let γ := Scheme.ΓSpecIso (CommRingCat.of (RingOf a l))
  change γ.hom (γ.inv (structural a l c)) = structural a l c
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom γ.inv_hom_id) _

end Kap15.QuadricCycle.Chart
#print axioms Kap15.QuadricCycle.Chart.chart_over_base
