import H4TowerTenClifford

/-! # 五本ずつの反交換作用を十本に合わせる

D × D の二つの成分を入れ替えながら、最初の五本は左から、
最後の五本は右から掛ける。右からの作用は一方に負号を付ける。
-/
noncomputable section
open Kap15 Kap15.Index Kap15.Nine CliffordAlgebra Module
open QuadraticMap PfTenKNCliffordVolume
namespace H4.Tower.Ten
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 575000

variable {F : Type} [Field F]
variable {D : Type} [Ring D] [Algebra F D]

def left (F : Type) [Field F] [Algebra F D] (x : D) : End F (D × D) :=
  ((LinearMap.mulLeft F x).comp (LinearMap.snd F D D)).prod
    ((LinearMap.mulLeft F x).comp (LinearMap.fst F D D))

def right (F : Type) [Field F] [Algebra F D] (x : D) : End F (D × D) :=
  ((LinearMap.mulRight F x).comp (LinearMap.snd F D D)).prod
    (-((LinearMap.mulRight F x).comp (LinearMap.fst F D D)))

def sign (F D : Type) [Field F] [Ring D] [Algebra F D] : End F (D × D) :=
  (LinearMap.fst F D D).prod (-(LinearMap.snd F D D))

theorem sign_sq : sign F D * sign F D = 1 := by
  apply LinearMap.ext
  intro z
  change (z.1,- -z.2) = z
  rw [neg_neg]

theorem sign_left (x : D) : left F x * sign F D = -(sign F D * left F x) := by
  apply LinearMap.ext
  intro z
  change (x * -z.2,x * z.1) = (-(x * z.2),- -(x * z.1))
  rw [mul_neg,neg_neg]

theorem sign_right (x : D) : right F x * sign F D = -(sign F D * right F x) := by
  apply LinearMap.ext
  intro z
  change (-z.2 * x,-(z.1*x)) = (-(z.2*x),- - -(z.1*x))
  rw [neg_mul,neg_neg]

theorem left_sq {x : D} {a : F} (h : x*x = algebraMap F D a) :
    left F x * left F x = algebraMap F _ a := by
  apply LinearMap.ext
  intro z
  change (x*(x*z.1),x*(x*z.2)) = (a • z.1,a • z.2)
  rw [←mul_assoc,←mul_assoc,h,Algebra.smul_def,Algebra.smul_def]

theorem right_sq {x : D} {a : F} (h : x*x = algebraMap F D (-a)) :
    right F x * right F x = algebraMap F _ a := by
  apply LinearMap.ext
  intro z
  change (-(z.1*x)*x,-(z.2*x*x)) = (a • z.1,a • z.2)
  rw [neg_mul,mul_assoc,mul_assoc,h,map_neg,mul_neg,mul_neg,neg_neg,neg_neg,
    ← Algebra.commutes,← Algebra.commutes,← Algebra.smul_def,← Algebra.smul_def]

theorem left_anti {x y : D} (h : x*y = -(y*x)) :
    left F x * left F y = -(left F y * left F x) := by
  apply LinearMap.ext
  intro z
  change (x*(y*z.1),x*(y*z.2)) = (-(y*(x*z.1)),-(y*(x*z.2)))
  simp only [←mul_assoc,h,neg_mul]

theorem right_anti {x y : D} (h : x*y = -(y*x)) :
    right F x * right F y = -(right F y * right F x) := by
  apply LinearMap.ext
  intro z
  change (-(z.1*y)*x,-(z.2*y*x)) = (-(-(z.1*x)*y),- -(z.2*x*y))
  simp only [neg_mul,neg_neg,mul_assoc,h,mul_neg]

theorem both_anti (x y : D) : left F x * right F y = -(right F y * left F x) := by
  apply LinearMap.ext
  intro z
  change (x * -(z.1*y),x*(z.2*y)) = (-(x*z.1*y),- -(x*z.2*y))
  rw [mul_neg,neg_neg,mul_assoc,mul_assoc]

#print axioms both_anti
end H4.Tower.Ten
end
