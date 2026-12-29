import H4TowerOddFrame

/-! # 二つの偶 Clifford 作用から差形式の作用を作るブロック

十変数の側は左から対角に作用する。九変数の側は右から作用し、
二成分を交換する。最初の係数の比 r を入れるので相似変換を要しない。
-/
noncomputable section
namespace H4.Tower.Compare
open Kap15 Kap15.Index Kap15.Nine Module CliffordAlgebra
open PfTenKNEvenCliffordBaseChange
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {K D : Type} [Field K] [Ring D] [Algebra K D]

def diag (K : Type) [Field K] [Algebra K D] (x : D) : End K (D × D) :=
  (LinearMap.mulLeft K x).prodMap (-(LinearMap.mulLeft K x))

def off (r : K) (x y : D) : End K (D × D) :=
  (r • ((LinearMap.mulRight K x).comp (LinearMap.snd K D D))).prod
    ((LinearMap.mulRight K y).comp (LinearMap.fst K D D))

theorem diag_sq {x : D} {t : K} (h : x*x = algebraMap K D t) :
    diag K x * diag K x = algebraMap K _ t := by
  apply LinearMap.ext
  intro v
  change (x*(x*v.1),-(x * -(x*v.2))) = (t • v.1,t • v.2)
  rw [mul_neg,neg_neg,←mul_assoc,←mul_assoc,h,Algebra.smul_def,Algebra.smul_def]

theorem diag_anti {x y : D} (h : x*y = -(y*x)) :
    diag K x * diag K y = -(diag K y * diag K x) := by
  apply LinearMap.ext
  intro v
  change (x*(y*v.1),-(x * -(y*v.2))) = (-(y*(x*v.1)),- -(y * -(x*v.2)))
  simp only [mul_neg,neg_neg,←mul_assoc,h,neg_mul]

theorem diag_off (r : K) (x y z : D) :
    diag K x * off r y z = -(off r y z * diag K x) := by
  apply LinearMap.ext
  intro v
  change (x*(r • (v.2*y)), -(x*(v.1*z))) = (-(r • (-(x*v.2)*y)),-(x*v.1*z))
  rw [neg_mul,smul_neg,neg_neg,mul_smul_comm,mul_assoc,mul_assoc]

theorem off_sq (r : K) {x y : D} {t : K}
    (h : y*x = algebraMap K D t) (h' : x*y = algebraMap K D t) :
    off r x y * off r x y = algebraMap K _ (r*t) := by
  apply LinearMap.ext
  intro v
  change (r • (v.1*y*x), (r • (v.2*x))*y) = ((r*t) • v.1,(r*t) • v.2)
  rw [smul_mul_assoc,mul_assoc,mul_assoc,h,h',← Algebra.commutes,← Algebra.commutes,
    ← Algebra.smul_def,← Algebra.smul_def,mul_smul,mul_smul]

theorem off_anti (r : K) {x y z w : D} (h : w*x = -(y*z)) (h' : z*y = -(x*w)) :
    off r x y * off r z w = -(off r z w * off r x y) := by
  apply LinearMap.ext
  intro v
  change (r • (v.1*w*x), (r • (v.2*z))*y) = (-(r • (v.1*y*z)),-((r • (v.2*x))*w))
  simp only [smul_mul_assoc, mul_assoc, h, h', mul_neg, smul_neg]

#print axioms diag_off
#print axioms off_sq
#print axioms off_anti
end H4.Tower.Compare
end
