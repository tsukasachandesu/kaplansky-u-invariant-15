/-
OpenAI math, Apache 2.0 (../Integration/LICENSE-Apache-2.0).
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Geo/Point/Density.lean
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/Scheme/Image.lean

Lean 4.34.1 → 4.33.1. Only the four needed declarations are included.
The module wrappers and imports are combined. The proofs are unchanged.
-/
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Geometrically.Integral

namespace AlgebraicGeometry

open CategoryTheory Limits

universe u

variable {X Y Z W S T : Scheme.{u}}

namespace IsSchemeTheoreticallyDominant

lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSchemeTheoreticallyDominant (f ≫ g)] :
    IsSchemeTheoreticallyDominant g :=
  ⟨le_bot_iff.mp ((f.le_ker_comp g).trans (f ≫ g).ker_eq_bot.le)⟩

lemma isIso (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] [IsClosedImmersion f] :
    IsIso f := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr f.ker_eq_bot

end IsSchemeTheoreticallyDominant

end AlgebraicGeometry

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem isOpenImmersion_of_isSchemeTheoreticallyDominant
    [QuasiCompact f] [IsImmersion f] [IsSchemeTheoreticallyDominant f] : IsOpenImmersion f := by
  have : IsSchemeTheoreticallyDominant (f.toImage ≫ f.imageι) := by simpa
  have := IsSchemeTheoreticallyDominant.of_comp f.toImage f.imageι
  have := IsSchemeTheoreticallyDominant.isIso f.imageι
  rw [← f.toImage_imageι]
  infer_instance

theorem isOpenImmersion_of_isDominant [QuasiCompact f] [IsImmersion f]
    [IsDominant f] [IsReduced Y] : IsOpenImmersion f :=
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  isOpenImmersion_of_isSchemeTheoreticallyDominant f

end OAI.NumberTheory.Vojta.Geometry

#check AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_comp
#check AlgebraicGeometry.IsSchemeTheoreticallyDominant.isIso
#check OAI.NumberTheory.Vojta.Geometry.isOpenImmersion_of_isDominant
#print axioms AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_comp
#print axioms AlgebraicGeometry.IsSchemeTheoreticallyDominant.isIso
#print axioms OAI.NumberTheory.Vojta.Geometry.isOpenImmersion_of_isSchemeTheoreticallyDominant
#print axioms OAI.NumberTheory.Vojta.Geometry.isOpenImmersion_of_isDominant
