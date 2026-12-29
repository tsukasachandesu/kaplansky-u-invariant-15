import H4LinesPointNumbers
import H4LinesRR

/-! # 六直線の積での合同式と二つの有理特性数の整数性の同値 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines.PointRR
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.HRR H4.HRR.GradedComplete
open scoped IsMulCommutative TensorProduct
set_option synthInstance.maxHeartbeats 100000
variable (W : Variety)

/-- 分母は作用素を有理化した後でのみ導入する。 -/
abbrev QOps := ℚ ⊗[ℤ] (opsRing W)

def rationalize : opsRing W →+* QOps W :=
  (Algebra.TensorProduct.includeRight : opsRing W →ₐ[ℤ] QOps W).toRingHom

def degreeQ : QOps W →ₗ[ℚ] ℚ :=
  (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap.comp
    ((integrate W).toIntLinearMap.baseChange ℚ)

theorem on_integer (z : opsRing W) :
    degreeQ W (rationalize W z) = ↑(integrate W z) := by
  change degreeQ W (1 ⊗ₜ[ℤ] z) = _
  rw [degreeQ,LinearMap.comp_apply,LinearMap.baseChange_tmul,LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.rid_tmul]
  change integrate W z • (1:ℚ) = _
  rw [zsmul_eq_mul,mul_one]

def rankZero := Newton.character (fun i => rationalize W (tangent W i))

def integral₃ : ℚ :=
  degreeQ W (PowerSeries.coeff 3 (virtual₃ (rankZero W) * td (rankZero W)))
def integral₆ : ℚ :=
  degreeQ W (PowerSeries.coeff 6 (ch₆ (rankZero W) * td (rankZero W)))

/-- 実際の W の整数 Chow 類を点まで押した値。HRR はまだ使わない。 -/
theorem degrees_eq :
    (degree₃ W : ℚ) = 2 * integral₃ W ∧ (degree₆ W : ℚ) = 4 * integral₆ W := by
  obtain ⟨a,b⟩ := Newton.integral_image (rationalize W) (tangent W)
  unfold degree₃ degree₆
  rw [← on_integer,← on_integer,a,b]
  constructor
  · rw [two_mul,map_add,two_mul]; rfl
  · rw [show (4:QOps W) = 2+2 by norm_num,add_mul,two_mul,map_add,map_add]
    unfold integral₆ rankZero
    ring

def integralValue (q : ℚ) : Prop := ∃ n : ℤ, q = (n : ℚ)

theorem point_iff :
    (4 * number₃ W = 0 ↔ integralValue (integral₃ W)) ∧
    (2 * number₆ W = 0 ↔ integralValue (integral₆ W)) := by
  obtain ⟨a,b⟩ := point_numbers W
  obtain ⟨u,v⟩ := degrees_eq W
  rw [a,b,show (4:ZMod 8) = ↑(4:ℤ) by decide,show (2:ZMod 8) = ↑(2:ℤ) by decide,
    ← Int.cast_mul,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat]
  constructor
  · constructor
    · intro h
      obtain ⟨n,hn⟩ : (2:ℤ) ∣ degree₃ W := by omega
      refine ⟨n,?_⟩
      rw [hn,Int.cast_mul,Int.cast_ofNat] at u
      linarith
    · rintro ⟨n,hn⟩
      rw [hn] at u
      have : degree₃ W = 2*n := by exact_mod_cast u
      omega
  · constructor
    · intro h
      obtain ⟨n,hn⟩ : (4:ℤ) ∣ degree₆ W := by omega
      refine ⟨n,?_⟩
      rw [hn,Int.cast_mul,Int.cast_ofNat] at v
      linarith
    · rintro ⟨n,hn⟩
      rw [hn] at v
      have : degree₆ W = 4*n := by exact_mod_cast v
      omega

theorem profile_iff_integral :
    (∀ x ∈ (moduleAt 6).M 2, profile x ∈ H4.Work.T09.Seed.seedGroup) ↔
    (∀ Y : Variety, Y.dim = 3 → integralValue (integral₃ Y)) ∧
    (∀ Y : Variety, Y.dim = 6 → integralValue (integral₆ Y)) := by
  rw [profile_iff]
  exact and_congr (forall_congr' fun Y => imp_congr_right fun _ => (point_iff Y).1)
    (forall_congr' fun Y => imp_congr_right fun _ => (point_iff Y).2)

#check degrees_eq
#check point_iff
#check profile_iff_integral
#print axioms degrees_eq
#print axioms point_iff
#print axioms profile_iff_integral
end H4.Stacks433.EulerGeometry.Lines.PointRR
end
