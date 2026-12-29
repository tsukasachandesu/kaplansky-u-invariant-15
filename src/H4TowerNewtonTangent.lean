import H4TowerNewtonFilter
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-! # 六平面の根における第三 Newton 和

x は U* の六根。Q の係数は ∏(1−xᵢt)⁻¹ の次数 1,2,3 である。
15U* − U*⊗U − Sym²U* の第三 Newton 和を計算する。
ここでは幾何的な接束との同定を使わない。
-/
namespace H4.Tower.Newton
open Finset
variable {R : Type} [CommRing R]
set_option maxHeartbeats 2200000

/-- 完全対称式。添字は弱い降順で取る。 -/
def completeSix (x : ℕ → R) : ℕ → R
  | 0 => 1
  | 1 => ∑ i ∈ range 6, x i
  | 2 => ∑ i ∈ range 6, ∑ j ∈ range (i+1), x i * x j
  | 3 => ∑ i ∈ range 6, ∑ j ∈ range (i+1), ∑ k ∈ range (j+1), x i * x j * x k
  | _ => 0

def ambientCube (q : ℕ → R) : R :=
  8 * q 1 ^ 3 - 21 * q 1 * q 2 + 15 * q 3

theorem tangent_roots (x : ℕ → R) :
    15 * (∑ i ∈ range 6, x i ^ 3) -
      (∑ i ∈ range 6, ∑ j ∈ range 6, (x i - x j)^3) -
      (∑ i ∈ range 6, ∑ j ∈ range (i+1), (x i + x j)^3) =
      ambientCube (completeSix x) := by
  simp only [ambientCube,completeSix,sum_range_succ,sum_range_zero]
  ring

/-- 分裂側では個々の入力での Q₂ と Q₃ の二等分だけでよい。 -/
theorem ambientCube_even {G : Type} [AddCommGroup G]
    (ρ : R →+* AddMonoid.End G) (q : ℕ → R) (x b c : G)
    (h₂ : ρ (q 2) x = (2:ℤ) • b) (h₃ : ρ (q 3) x = (2:ℤ) • c) :
    ρ (ambientCube q) x = (2:ℤ) •
      ((4:ℤ) • ρ (q 1 ^ 3) x - (21:ℤ) • ρ (q 1) b + (15:ℤ) • c) := by
  have e : ambientCube q = (8:ℤ) • q 1 ^ 3 - (21:ℤ) • (q 1 * q 2) + (15:ℤ) • q 3 := by
    simp [ambientCube,zsmul_eq_mul,mul_assoc]
  rw [e,map_add,map_sub,map_zsmul,map_zsmul,map_zsmul,map_mul]
  change (8:ℤ) • ρ (q 1 ^ 3) x - (21:ℤ) • ρ (q 1) (ρ (q 2) x) +
    (15:ℤ) • ρ (q 3) x = _
  rw [h₂,h₃,map_zsmul]
  abel

/-- 旗の次数の商環では positive_nine の最初の三項で十分。 -/
theorem ambientCube_mem (I : Ideal R) (q : ℕ → R)
    (pos : ∀ i, 0 < i → q 7*q 6*q 5*q 4*q 3*q i ∈ I) :
    q 7*q 6*q 5*q 4*q 3 * ambientCube q ∈ I := by
  let p := q 7*q 6*q 5*q 4*q 3
  have h : p * ambientCube q =
      (8 * q 1^2) * (p * q 1) - (21 * q 1) * (p * q 2) + 15 * (p * q 3) := by
    unfold ambientCube
    ring
  rw [show q 7*q 6*q 5*q 4*q 3 = p by rfl,h]
  exact I.add_mem (I.sub_mem (I.mul_mem_left _ (pos 1 (by decide)))
    (I.mul_mem_left _ (pos 2 (by decide)))) (I.mul_mem_left _ (pos 3 (by decide)))

#print axioms tangent_roots
#print axioms ambientCube_even
#print axioms ambientCube_mem
end H4.Tower.Newton
