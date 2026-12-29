import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # 一回の一般鏡映で全ての真の座標ブロックの平方和を非零にする

分母を払った鏡映を使う。定数ベクトルは任意で、鏡映パラメータは共通。
座標軸と二座標の差への特殊化だけを使う。
-/
noncomputable section
namespace H4.CommonField.Eighth
open MvPolynomial
set_option maxHeartbeats 700000
variable {I : Type} [Fintype I] {R : Type} [CommRing R]

def norm2 (u : I → R) := ∑ i, (u i)^2

def reflect (u x : I → R) (i : I) :=
  norm2 u * x i - 2 * (∑ j, u j * x j) * u i

theorem reflect_norm (u x : I → R) :
    norm2 (reflect u x) = norm2 u ^ 2 * norm2 x := by
  let q := norm2 u
  let d := 2 * (∑ j, u j * x j)
  have e (i : I) : reflect u x i ^ 2 =
      q^2 * x i ^ 2 + d^2 * u i ^ 2 - (2*q*d) * (u i * x i) := by
    change (q * x i - d * u i)^2 = _
    ring
  unfold norm2
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold q d norm2
  ring

variable {F K : Type} [Field F] [Field K]
def mirror (x : I → F) : I → MvPolynomial I F :=
  reflect X (fun i => C (x i))

theorem specialize (x u : I → F) (i : I) :
    eval u (mirror x i) = reflect u x i := by
  simp [mirror,reflect,norm2,map_sum]

variable [DecidableEq I]
private theorem axis_square (x : I → F) (j i : I) :
    reflect (Pi.single j 1) x i ^ 2 = x i ^ 2 := by
  by_cases h : i = j
  · subst i
    simp [reflect,norm2,Pi.single_apply,ite_pow,ite_mul]
    ring
  · simp [reflect,norm2,Pi.single_apply,ite_pow,ite_mul,h]

private theorem swap_value (x : I → F) {j k : I} (h : j ≠ k) (i : I) :
    reflect (Pi.single j 1 - Pi.single k 1) x i = 2 * x (Equiv.swap j k i) := by
  have n : norm2 ((Pi.single j 1 - Pi.single k 1) : I → F) = 2 := by
    have f (l : I) : (((Pi.single j 1 - Pi.single k 1) : I → F) l)^2 =
        (if l = j then (1:F) else 0) + (if l = k then 1 else 0) := by
      by_cases a : l = j
      · subst l; simp [h]
      by_cases b : l = k
      · subst l; simp [a]
      simp [a,b]
    simp only [norm2,f,Finset.sum_add_distrib]
    simp [one_add_one_eq_two]
  rw [reflect,n]
  simp only [Pi.sub_apply,Pi.single_apply,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  by_cases a : i = j
  · subst i; simp [h]; ring
  by_cases b : i = k
  · subst i; simp [a]; ring
  rw [Equiv.swap_apply_of_ne_of_ne a b,if_neg a,if_neg b]
  ring

/-- 一つの一般鏡映が全ての非零定数ベクトル、全ての真の非空ブロックで働く。 -/
theorem mirror_block [CharZero F] (f : MvPolynomial I F →+* K) (hf : Function.Injective f)
    (x : I → F) (hx : x ≠ 0) (S : Finset I) (hs : S.Nonempty) (ht : ∃ k, k ∉ S) :
    ∑ i ∈ S, f (mirror x i) ^ 2 ≠ 0 := by
  intro bad
  have zero : ∑ i ∈ S, mirror x i ^ 2 = 0 := by
    apply hf
    simpa only [map_sum,map_pow,map_zero] using bad
  have z (u : I → F) : ∑ i ∈ S, reflect u x i ^ 2 = 0 := by
    simpa only [map_sum,map_pow,map_zero,specialize] using congrArg (eval u) zero
  obtain ⟨j,hj⟩ := hs
  obtain ⟨k,hk⟩ := ht
  have init : ∑ i ∈ S, x i ^ 2 = 0 := by
    simpa only [axis_square] using z (Pi.single j 1)
  have eq (a b : I) (ha : a ∈ S) (hb : b ∉ S) : x a ^ 2 = x b ^ 2 := by
    have ne : a ≠ b := fun e => hb (e ▸ ha)
    have e := z (Pi.single a 1 - Pi.single b 1)
    simp only [swap_value x ne,mul_pow,← Finset.mul_sum] at e
    have s := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ two_ne_zero)
    rw [← Finset.sum_erase_add _ _ ha,Equiv.swap_apply_left] at s
    have t : ∑ i ∈ S.erase a, x (Equiv.swap a b i) ^ 2 = ∑ i ∈ S.erase a, x i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨ia,hi⟩ := Finset.mem_erase.mp hi
      rw [Equiv.swap_apply_of_ne_of_ne ia (show i ≠ b from fun e => hb (e ▸ hi))]
    rw [t] at s
    have u := init
    rw [← Finset.sum_erase_add _ _ ha] at u
    exact add_left_cancel (u.trans s.symm)
  have same (i : I) : x i ^ 2 = x k ^ 2 := by
    by_cases h : i ∈ S
    · exact eq i k h hk
    exact (eq j i hj h).symm.trans (eq j k hj hk)
  have nz : (S.card : F) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨j,hj⟩).ne'
  have van : x k ^ 2 = 0 := by
    have e := (Finset.sum_congr (s₁:=S) rfl (fun i _ => same i)).symm.trans init
    rw [Finset.sum_const,nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left nz
  apply hx
  exact funext fun i => sq_eq_zero_iff.mp ((same i).trans van)

#print axioms reflect_norm
#print axioms mirror_block
end H4.CommonField.Eighth
end
