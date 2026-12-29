import H4TowerNull

/-! # 原始イデアルと有限個の素元の回避

スカラーに有理数を用いる。直線上で素元の倍数となる点は、
両端の少なくとも一方で割り切れない限り高々一つ。
-/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsDomain R]

def Primitive (I : Ideal R) : Prop :=
  I ≠ ⊥ ∧ ∀ d : R, Prime d → ∃ a ∈ I, ¬ d ∣ a

theorem primitive_top : Primitive (⊤ : Ideal R) :=
  ⟨top_ne_bot,fun d hd => ⟨1,trivial,fun e => hd.not_unit (isUnit_of_dvd_one e)⟩⟩

theorem Primitive.unit_of_common {I : Ideal R} (hi : Primitive I) [UniqueFactorizationMonoid R]
    {d : R} (hd : ∀ x ∈ I, d ∣ x) : IsUnit d := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi.1
  have nd : d ≠ 0 := ne_zero_of_dvd_ne_zero nx (hd x hx)
  revert hd
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nd rfl).elim
  | h₂ u hu => exact fun _ => hu
  | h₃ a p ha hp _ =>
    intro h
    obtain ⟨z,hz,ne⟩ := hi.2 p hp
    exact (ne (dvd_of_mul_right_dvd (h z hz))).elim

theorem primes_of [UniqueFactorizationMonoid R] (x : R) (nx : x ≠ 0) :
    ∃ s : Finset R, (∀ d ∈ s, Prime d) ∧
      ∀ y, (∀ d ∈ s, ¬ d ∣ y) → IsRelPrime x y := by
  classical
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nx rfl).elim
  | h₂ u hu => exact ⟨∅,by simp,fun _ _ => hu.isRelPrime_left⟩
  | h₃ a p ha hp ih =>
    obtain ⟨s,good,h⟩ := ih ha
    refine ⟨insert p s,?_,?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl|mem
      · exact hp
      · exact good d mem
    · intro y hy
      exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr
        (hy p (Finset.mem_insert_self _ _))).mul_left
        (h y (fun d hd => hy d (Finset.mem_insert_of_mem hd)))

variable [Algebra ℚ R]

theorem bad_scalar {a b d : R} (h : ¬ d ∣ a ∨ ¬ d ∣ b) :
    {t : ℚ | d ∣ a + algebraMap ℚ R t * b}.Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  change d ∣ a + algebraMap ℚ R x * b at hx
  change d ∣ a + algebraMap ℚ R y * b at hy
  by_contra hxy
  have u := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy)).map (algebraMap ℚ R)
  have hb : d ∣ b := by
    apply u.dvd_mul_left.mp
    rw [map_sub,sub_mul]
    simpa using dvd_sub hx hy
  have ha : d ∣ a := by
    simpa using dvd_sub hx (dvd_mul_of_dvd_right hb (algebraMap ℚ R x))
  exact h.elim (fun n => n ha) (fun n => n hb)

theorem choose_scalar {a b c e : R} {s : Finset R} (hc : c ≠ 0)
    (h : ∀ d ∈ s, ¬ d ∣ a ∨ ¬ d ∣ b) :
    ∃ t : ℚ, c + algebraMap ℚ R t * e ≠ 0 ∧
      ∀ d ∈ s, ¬ d ∣ a + algebraMap ℚ R t * b := by
  let bad (d : R) := {t : ℚ | d ∣ a + algebraMap ℚ R t * b}
  have f : (⋃ d ∈ s, bad d).Finite :=
    s.finite_toSet.biUnion (fun d hd => bad_scalar (h d hd))
  have z := bad_scalar (d:=(0:R)) (a:=c) (b:=e) (Or.inl (by simpa using hc))
  obtain ⟨t,ht⟩ := (z.union f).exists_notMem
  refine ⟨t,?_,fun d hd he => ht (Or.inr (Set.mem_biUnion hd he))⟩
  intro he
  exact ht (Or.inl (zero_dvd_iff.mpr he))

#print axioms Primitive.unit_of_common
#print axioms choose_scalar
end H4.Tower
end
