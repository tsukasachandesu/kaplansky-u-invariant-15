import Mathlib

/-! # 五変数の多項式の次数成分

各生成元の次数だけずらして使えるよう、負の次数の成分は零とする。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]

abbrev P (K : Type) [Field K] := MvPolynomial (Fin 5) K
abbrev A (q : P K) := QuadraticAlgebra (P K) q 0

def part (n : ℤ) : P K →ₗ[K] P K :=
  if 0 ≤ n then homogeneousComponent n.toNat else 0

def Pure (n : ℤ) (f : P K) : Prop := part n f = f

variable {n m : ℤ} {f g : P K}

theorem part_coeff (n : ℤ) (f : P K) (a : Fin 5 →₀ ℕ) :
    MvPolynomial.coeff a (part n f) = if (a.degree : ℤ) = n then MvPolynomial.coeff a f else 0 := by
  unfold part
  split
  · rw [coeff_homogeneousComponent]
    split_ifs <;> first | rfl | omega
  · rw [if_neg (by omega)]
    simp

theorem pure_iff : Pure n f ↔ ∀ a, MvPolynomial.coeff a f ≠ 0 → (a.degree : ℤ) = n := by
  constructor
  · intro h a ne
    by_contra hne
    apply ne
    rw [←show part n f = f from h,part_coeff,if_neg hne]
  · intro h
    unfold Pure
    ext a
    rw [part_coeff]
    split
    · rfl
    · rename_i hh
      exact (not_ne_iff.mp (fun ne => hh (h a ne))).symm

theorem pure_part (n : ℤ) (f : P K) : Pure n (part n f) := by
  apply pure_iff.mpr
  intro a ha
  by_contra h
  exact ha (by rw [part_coeff,if_neg h])

theorem Pure.neg_degree (h : Pure n f) (hn : n < 0) : f = 0 := by
  rw [←show part n f = f from h]
  simp [part,not_le.mpr hn]

theorem Pure.constant (h : Pure n f) (hn : n ≠ 0) : constantCoeff f = 0 := by
  by_contra he
  rw [constantCoeff_eq] at he
  exact hn (by simpa using (pure_iff.mp h 0 he).symm)

theorem Pure.eq_const (h : Pure 0 f) : f = C (constantCoeff f) := by
  simpa [part,constantCoeff_eq] using (show part 0 f = f from h).symm

theorem part_mul (n : ℤ) (f : P K) (hg : Pure m g) :
    part n (f*g) = part (n-m) f * g := by
  ext a
  rw [part_coeff,coeff_mul,coeff_mul]
  rw [Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [part_coeff]
  by_cases ne : MvPolynomial.coeff b.2 g = 0
  · simp [ne]
  have d := pure_iff.mp hg _ ne
  have eq : b.1 + b.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
  have e : a.degree = b.1.degree + b.2.degree := by rw [←eq,map_add]
  split_ifs <;> first | rfl | exact (zero_mul _).symm | omega

theorem Pure.mul (hf : Pure n f) (hg : Pure m g) : Pure (n+m) (f*g) := by
  unfold Pure
  rw [part_mul _ _ hg,add_sub_cancel_right,hf]

theorem pure_nat {d : ℕ} (h : f.IsHomogeneous d) : Pure (d : ℤ) f := by
  simp [Pure,part,homogeneousComponent_eq_self h]

theorem part_sum (d N : ℕ) (f : P K) (h : d + f.totalDegree ≤ N) :
    ∑ i ∈ Finset.range (N+1), part ((i:ℤ)-d) f = f := by
  ext a
  rw [coeff_sum]
  by_cases ne : MvPolynomial.coeff a f = 0
  · simp [part_coeff,ne]
  have le : a.degree ≤ f.totalDegree := le_of_not_gt
    (fun lt => ne (coeff_eq_zero_of_totalDegree_lt lt))
  have hi : d+a.degree ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem _ hi]
  · rw [part_coeff,if_pos (by omega)]
  · intro i _ hi
    rw [part_coeff,if_neg (by omega)]

#print axioms part_mul
#print axioms part_sum
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
