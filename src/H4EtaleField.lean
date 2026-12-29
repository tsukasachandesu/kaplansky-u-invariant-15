import H4GeometricQuadric
import Mathlib.RingTheory.Unramified.Field

/-! # 標数零の代数拡大は無限次でも幾何的に被約
Claude の完全部分体上のアフィンの場合と同じくテンソル積に移す。
代数拡大では有限生成部分代数が既に有限分離拡大である。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace H4.Etale
variable (F K : Type) [Field F] [Field K] [Algebra F K]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem reduced_algebraic [CharZero F] [Algebra.IsIntegral F K] :
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap F K))) := by
  rw [geometricallyReduced_iff,geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  have : _root_.IsReduced (L ⊗[F] K) := by
    apply IsReduced.tensorProduct_of_flat_of_forall_fg
    intro B hB
    have := Algebra.IsIntegral.of_injective B.val Subtype.val_injective
    let : Field B := (isField_of_isIntegral_of_isField' (Field.toIsField F)).toField
    have : Module.Finite F B := Algebra.finite_iff_isIntegral_and_finiteType.mpr
      ⟨inferInstance,B.fg_iff_finiteType.mp hB⟩
    have := Algebra.FormallyUnramified.of_isSeparable F B
    exact Algebra.FormallyUnramified.isReduced_of_field L (L ⊗[F] B)
  have : AlgebraicGeometry.IsReduced (Spec (.of (L ⊗[F] K))) := inferInstance
  exact isReduced_of_isOpenImmersion ((pullbackSpecIso F L K).symm ≪≫ pullbackSymmetry _ _).inv

theorem reduced [CharZero F] [FiniteDimensional F K] :
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap F K))) :=
  reduced_algebraic F K

#print axioms reduced_algebraic
#print axioms reduced
end H4.Etale
end
