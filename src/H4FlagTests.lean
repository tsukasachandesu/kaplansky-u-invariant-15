import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# 射影空間上の交点次数から取り出す整数係数

OpenAI の BlockUnitriangular.inv_mul に対応する箇所を mathlib だけで示す。
同じ長さの区画を下の二つの行変換で上三角にした後、より長い列の値は任意。
列の生成性、周囲の群の捩れの消滅、体拡大による列そのものの一致は使わない。
幾何学的な次数写像の構成は OpenAIFlagMoments.md を参照。
-/

noncomputable section
namespace H4.FlagTests

/-- P³ と P² × P¹ などで同じ長さの二列を区別する。 -/
theorem pair :
    (!![1, 0; -2, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 1; 2, 3] =
      !![1, 1; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- P⁶, P⁵ × P¹, P⁴ × P² および次の長さの三列に共通の行変換。 -/
theorem triple :
    (!![1, 0, 0; -2, 1, 0; 2, -2, 1] : Matrix (Fin 3) (Fin 3) ℤ) *
      !![1, 1, 1; 2, 3, 4; 2, 4, 7] = !![1, 1, 1; 0, 1, 2; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
    (D : Fin n → G →+ ℤ) (b : Fin n → G)

def table : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => D i (b j)

def extract (i : Fin n) : G →+ ℤ :=
  ∑ k, (table D b)⁻¹ i k • D k

theorem extract_apply (i : Fin n) (y : G) :
    extract D b i y = ∑ k, (table D b)⁻¹ i k * D k y := by
  simp [extract]

/-- 下半分と対角だけで全ての指定列に対する値が決まる。 -/
theorem extract_column (h : ∀ i j, j ≤ i → D i (b j) = if i = j then 1 else 0)
    (i j : Fin n) : extract D b i (b j) = if i = j then 1 else 0 := by
  have up : (table D b).IsUpperTriangular := by
    intro i j lt
    change j < i at lt
    exact (h i j lt.le).trans (if_neg lt.ne')
  have det : (table D b).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular up]
    exact Finset.prod_eq_one fun i _ => (h i i le_rfl).trans (if_pos rfl)
  rw [extract_apply]
  change ((table D b)⁻¹ * table D b) i j = _
  rw [Matrix.nonsing_inv_mul _ (by rw [det]; exact isUnit_one), Matrix.one_apply]

/-- 体拡大で 2 冪倍の列が移ればよい。消去は必ず ℤ で行う。 -/
theorem extract_map (E : Fin n → H →+ ℤ) (c : Fin n → H) (f : G →+ H)
    (degrees : ∀ i y, E i (f y) = D i y)
    (cols : ∀ j, ∃ k : ℕ, ((2 : ℤ)^k) • f (b j) = ((2 : ℤ)^k) • c j)
    (i : Fin n) (y : G) : extract E c i (f y) = extract D b i y := by
  have ht : table E c = table D b := by
    ext a j
    obtain ⟨k, hk⟩ := cols j
    have eq := congrArg (E a) hk
    rw [map_zsmul, map_zsmul, degrees, zsmul_eq_mul, zsmul_eq_mul] at eq
    exact mul_left_cancel₀ (pow_ne_zero k (by decide : (2 : ℤ) ≠ 0)) eq.symm
  simp only [extract_apply, ht, degrees]

/-- 階数の上界だけで、指定列上の整数値が決める写像は一意になる。
    余分な捩れを許し、有限生成性も仮定しない。 -/
theorem extract_unique (h : ∀ i j, j ≤ i → D i (b j) = if i = j then 1 else 0)
    (rank : Module.rank ℤ G ≤ n) (i : Fin n) (u : G →+ ℤ)
    (hu : ∀ j, u (b j) = if i = j then 1 else 0) :
    u = extract D b i := by
  ext y
  by_contra ne
  let w := u - extract D b i
  have wy : w y ≠ 0 := sub_ne_zero.mpr ne
  have wb (j : Fin n) : w (b j) = 0 := by simp [w, hu, extract_column D b h]
  have ind : LinearIndependent ℤ (Fin.cons y b : Fin (n+1) → G) := by
    rw [Fintype.linearIndependent_iff]
    intro a eq
    rw [Fin.sum_univ_succ] at eq
    simp only [Fin.cons_zero, Fin.cons_succ] at eq
    have z := congrArg w eq
    simp only [map_add, map_sum, map_zsmul, wb, smul_zero, Finset.sum_const_zero,
      add_zero, map_zero, zsmul_eq_mul] at z
    have az : a 0 = 0 := by simpa using (mul_eq_zero.mp z).resolve_right wy
    rw [az, zero_smul, zero_add] at eq
    intro k
    refine Fin.cases az (fun j => ?_) k
    have t := congrArg (extract D b j) eq
    simpa [map_sum, map_zsmul, extract_column D b h, zsmul_eq_mul] using t
  have bad := ind.cardinal_lift_le_rank.trans (Cardinal.lift_le.mpr rank)
  simp at bad

/-- 比較元に階数上界があれば、試験族の選び方は体ごとに独立でよい。 -/
theorem extract_map_of_rank (E : Fin n → H →+ ℤ) (c : Fin n → H) (f : G →+ H)
    (h : ∀ i j, j ≤ i → D i (b j) = if i = j then 1 else 0)
    (h' : ∀ i j, j ≤ i → E i (c j) = if i = j then 1 else 0)
    (rank : Module.rank ℤ G ≤ n)
    (cols : ∀ j, ∃ k : ℕ, ((2 : ℤ)^k) • f (b j) = ((2 : ℤ)^k) • c j)
    (i : Fin n) : (extract E c i).comp f = extract D b i := by
  apply extract_unique D b h rank
  intro j
  obtain ⟨k, hk⟩ := cols j
  have eq := congrArg (extract E c i) hk
  rw [map_zsmul, map_zsmul, extract_column E c h', zsmul_eq_mul, zsmul_eq_mul] at eq
  exact mul_left_cancel₀ (pow_ne_zero k (by decide : (2 : ℤ) ≠ 0)) eq

/-- OpenAI の smoothIntegralCycleExtension_principal が用いる mapDomain について、
    ℚ 係数への変換前のサイクル等式を復元できる。Chow 類の有理化には使わない。 -/
theorem cycle_eq_of_rat {X Y : Type*} (p : X → Y) (z : X →₀ ℤ) (w : Y →₀ ℤ)
    (h : Finsupp.mapDomain p (z.mapRange (fun a : ℤ => (a : ℚ)) Int.cast_zero) =
      w.mapRange (fun a : ℤ => (a : ℚ)) Int.cast_zero) :
    Finsupp.mapDomain p z = w := by
  rw [Finsupp.mapDomain_mapRange _ _ _ _ (fun a b => Int.cast_add a b)] at h
  exact Finsupp.mapRange_injective (fun a : ℤ => (a : ℚ)) Int.cast_zero Int.cast_injective h

#print axioms cycle_eq_of_rat
#print axioms extract_unique
#print axioms extract_map_of_rank
#print axioms pair
#print axioms triple
#print axioms extract_column
#print axioms extract_map
end H4.FlagTests
end
