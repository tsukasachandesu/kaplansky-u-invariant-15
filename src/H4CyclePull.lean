import H4LM

section
/-!
# 滑らかな引き戻しと外積の比較に必要な条件

各閉部分集合の既約成分を一般点の有限和で表す。以下で重複度を
1 とするのは、滑らかな引き戻しと標数零の体上の被約スキームの積を
想定しているためである。幾何学的な成分への分解と、その次数の公式、
特殊化したコボルディズム上の演算の存在は、この節では入力である。
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
open H4.Generic.Cycles
namespace H4.LM
namespace BaseChange
open System.Images
set_option maxHeartbeats 850000
variable {X Y T : Scheme.{0}}

/-- 既約成分の一般点を、重複度 1 で足す。 -/
def components [AlgebraicGeometry.IsNoetherian T] (s : Set T) : Z T :=
  let g : (genericPoints s).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  ∑ x ∈ g.toFinset, Finsupp.single x.val 1

def pullCycle [AlgebraicGeometry.IsNoetherian Y] (f : Y ⟶ X) : Z X →+ Z Y :=
  extendPoints fun x => components (f ⁻¹' closure {x})

theorem pull_single [AlgebraicGeometry.IsNoetherian Y] (f : Y ⟶ X) (x : X) (m : ℤ) :
    pullCycle f (Finsupp.single x m) = m • components (f ⁻¹' closure {x}) :=
  extendPoints_single _ _ _

def productCycle [AlgebraicGeometry.IsNoetherian T] (f : T ⟶ X) (g : T ⟶ Y) :
    Z X →+ Z Y →+ Z T :=
  extendPoints fun x => extendPoints fun y =>
    components ((f ⁻¹' closure {x}) ∩ (g ⁻¹' closure {y}))

theorem product_single [AlgebraicGeometry.IsNoetherian T] (f : T ⟶ X) (g : T ⟶ Y)
    (x : X) (y : Y) (m d : ℤ) :
    productCycle f g (Finsupp.single x m) (Finsupp.single y d) =
      (m * d) • components ((f ⁻¹' closure {x}) ∩ (g ⁻¹' closure {y})) := by
  rw [productCycle,extendPoints_single,AddMonoidHom.smul_apply,extendPoints_single,mul_smul]


end BaseChange
end H4.LM
end
end
