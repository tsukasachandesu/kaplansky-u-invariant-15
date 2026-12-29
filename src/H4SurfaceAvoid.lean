import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Ring

/-!
# 余次元二の局所環で分子・分母を同時に選ぶ

Resolution/Foliation/AllRanks/Global/Assembly/LocallyPrincipalNearFiniteSet.lean
の exists_generator_near_finite_primes と同じく、コロンイデアルに素イデアル回避を適用。
分子と分母が既に単元であっても共通因子を選び、同じ局所パラメータ公式を使える。
-/
noncomputable section
namespace H4.Work.T04.Surface
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R]

/-- g = u/v が P で単元であること。位数が零という条件は用いない。 -/
def RegularUnit (u v : R) (P : Ideal R) [P.IsPrime] : Prop :=
  ∃ w : (Localization.AtPrime P)ˣ,
    algebraMap R (Localization.AtPrime P) u = algebraMap R (Localization.AtPrime P) v * w.val

theorem clear_local {u v : R} (P : Ideal R) [P.IsPrime] (e : RegularUnit u v P) :
    ∃ a c : R, a ∉ P ∧ c ∉ P ∧ c * u = v * a := by
  obtain ⟨w,hw⟩ := e
  obtain ⟨⟨a,c⟩,eq⟩ := IsLocalization.surj P.primeCompl w.val
  change w.val * algebraMap R (Localization.AtPrime P) c.val =
    algebraMap R (Localization.AtPrime P) a at eq
  have ha : IsUnit (algebraMap R (Localization.AtPrime P) a) := by
    rw [← eq]
    exact w.isUnit.mul (IsLocalization.map_units (Localization.AtPrime P) c)
  refine ⟨a,c.val,(IsLocalization.AtPrime.isUnit_to_map_iff _ P a).mp ha,c.property,?_⟩
  apply IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  rw [map_mul,map_mul,hw,← eq,mul_comm (algebraMap _ _ c.val),mul_assoc]

omit [IsDomain R] in
private theorem avoid {S : Set (Ideal R)} (fin : S.Finite)
    (prime : ∀ P ∈ S, P.IsPrime) (J : Ideal R) (each : ∀ P ∈ S, ¬ J ≤ P) :
    ∃ c ∈ J, ∀ P ∈ S, c ∉ P := by
  have h : ¬ ((J : Set R) ⊆ ⋃ P ∈ S, ((id P : Ideal R) : Set R)) := by
    rw [Ideal.subset_union_prime_finite fin (f:=id) ⊥ ⊥ (fun P hp _ _ => prime P hp)]
    exact fun ⟨P,hP,h⟩ => each P hP h
  obtain ⟨c,hc,h⟩ := Set.not_subset.mp h
  exact ⟨c,hc,fun P hP hp => h (Set.mem_iUnion₂.mpr ⟨P,hP,hp⟩)⟩

theorem common {u v : R} (hv : v ≠ 0) {S : Set (Ideal R)} (fin : S.Finite)
    (prime : ∀ P ∈ S, P.IsPrime)
    (loc : ∀ P, ∀ h : P ∈ S, @RegularUnit R _ u v P (prime P h)) :
    ∃ a c : R, c * u = v * a ∧ ∀ P ∈ S, a ∉ P ∧ c ∉ P := by
  let J := (Ideal.span {v}).colon ({u} : Set R)
  have each (P : Ideal R) (hp : P ∈ S) : ¬ J ≤ P := by
    let := prime P hp
    obtain ⟨a,c,_,hc,e⟩ := clear_local P (loc P hp)
    intro h
    apply hc
    apply h
    rw [show J = (Ideal.span {v}).colon ({u} : Set R) from rfl,Submodule.mem_colon]
    rintro _ (rfl : _ = u)
    exact Ideal.mem_span_singleton.mpr ⟨a,e⟩
  obtain ⟨c,hc,good⟩ := avoid fin prime J each
  obtain ⟨a,e⟩ := Ideal.mem_span_singleton.mp ((Submodule.mem_colon.mp hc) u rfl)
  change c * u = v * a at e
  refine ⟨a,c,e,fun P hP => ⟨?_,good P hP⟩⟩
  let := prime P hP
  obtain ⟨r,s,hr,_,es⟩ := clear_local P (loc P hP)
  have cross : c * r = a * s := by
    apply mul_left_cancel₀ hv
    calc
      v * (c * r) = c * (v * r) := by ring
      _ = v * (a * s) := by rw [← es,← mul_assoc v,← e]; ring
  intro ha
  exact (prime P hP).mul_notMem (good P hP) hr (cross.symm ▸ P.mul_mem_right s ha)

variable [IsNoetherianRing R] [IsLocalRing R]

def Along (u v b : R) : Prop :=
  ∀ P : Ideal R, ∀ hp : P ∈ (Ideal.span {b}).minimalPrimes, @RegularUnit R _ u v P hp.isPrime

theorem parameters {u v b : R} (hv : v ≠ 0) (hb : ¬ IsUnit b)
    (hdim : ringKrullDim R = 2) (loc : Along u v b) :
    ∃ a c : R, c * u = v * a ∧ a ≠ 0 ∧ c ≠ 0 ∧ ¬ IsUnit a ∧ ¬ IsUnit c ∧
      ∀ P ∈ (Ideal.span {b}).minimalPrimes, a ∉ P ∧ c ∉ P := by
  let J := Ideal.span {b}
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing R J
  have prime : ∀ P ∈ J.minimalPrimes, P.IsPrime := fun _ h => h.isPrime
  obtain ⟨a,c,e,good⟩ := common hv fin prime loc
  have low (P : Ideal R) (hp : P ∈ J.minimalPrimes) : ¬ maximalIdeal R ≤ P := by
    intro h
    have eq := le_antisymm (le_maximalIdeal hp.isPrime.ne_top) h
    have le : (P.height : WithBot ℕ∞) ≤ 1 :=
      WithBot.coe_le_coe.mpr (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
        (Ideal.span {b}) P hp)
    rw [eq,maximalIdeal_height_eq_ringKrullDim,hdim] at le
    exact (by norm_num : ¬ (2 : WithBot ℕ∞) ≤ 1) le
  obtain ⟨s,hs,avoidS⟩ := avoid fin prime (maximalIdeal R) low
  have both : ∀ P ∈ J.minimalPrimes, s * a ∉ P ∧ s * c ∉ P := by
    intro P h
    exact ⟨(prime P h).mul_notMem (avoidS P h) (good P h).1,
      (prime P h).mul_notMem (avoidS P h) (good P h).2⟩
  obtain ⟨P,hP,_⟩ := Ideal.exists_minimalPrimes_le
    (show J ≤ maximalIdeal R from Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb))
  exact ⟨s*a,s*c,by rw [mul_assoc,e,mul_left_comm],fun h => (both P hP).1 (h.symm ▸ P.zero_mem),
    fun h => (both P hP).2 (h.symm ▸ P.zero_mem),
    (maximalIdeal R).mul_mem_right a hs,(maximalIdeal R).mul_mem_right c hs,both⟩

#print axioms parameters
end H4.Work.T04.Surface
end
