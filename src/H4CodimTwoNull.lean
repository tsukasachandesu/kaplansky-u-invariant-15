import H4CodimTwoLength
import H4Cycles

/-! # 高さ二の局所長が表す整数サイクルとイデアル商 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Tower.CodimTwo
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 660000
open scoped Classical
variable {R : Type} [CommRing R]

def FiniteAtTwo (I : Ideal R) : Prop :=
  ∀ x : Spec (.of R), Order.coheight x = 2 → mult I x ≠ ⊤

def weight (I : Ideal R) (x : Spec (.of R)) : ℤ :=
  if Order.coheight x = 2 then (mult I x).toNat else 0

/-- 有限台性も有理同値も、同じ整数サイクルで実現する。 -/
def Null (I : Ideal R) : Prop :=
  FiniteAtTwo I ∧ ∃ z : H4.Generic.Cycles.Cycle (Spec (.of R)), cl 0 z = 0 ∧
    ∀ x, z x = weight I x

theorem null_top : Null (⊤ : Ideal R) := by
  have e (x : Spec (.of R)) : mult (⊤ : Ideal R) x = 0 := by rw [mult_at,Ideal.map_top]; simp
  exact ⟨fun x _ => by rw [e]; simp,0,map_zero _,fun x => by simp [weight,e]⟩

theorem weight_colon (Q : Ideal R) (a : R) (h : FiniteAtTwo Q) (x : Spec (.of R)) :
    weight Q x = weight (Q.colon {a}) x + weight (Q ⊔ Ideal.span {a}) x := by
  by_cases hx : Order.coheight x = 2
  · have e := h x hx
    rw [mult_colon Q a, Ne, ENat.add_eq_top, not_or] at e
    rw [weight,weight,weight,if_pos hx,if_pos hx,if_pos hx,mult_colon Q a,
      ENat.toNat_add e.1 e.2,Nat.cast_add]
  simp [weight,hx]

theorem finite_parts {Q : Ideal R} (a : R) (h : FiniteAtTwo Q) :
    FiniteAtTwo (Q.colon {a}) ∧ FiniteAtTwo (Q ⊔ Ideal.span {a}) := by
  have e (x : Spec (.of R)) (hx : Order.coheight x = 2) := h x hx
  simp only [mult_colon Q a,Ne,ENat.add_eq_top,not_or] at e
  exact ⟨fun x hx => (e x hx).1,fun x hx => (e x hx).2⟩

theorem null_add (Q : Ideal R) (a : R)
    (u : Null (Q.colon {a})) (v : Null (Q ⊔ Ideal.span {a})) : Null Q := by
  obtain ⟨hu,z,hz,ez⟩ := u
  obtain ⟨hv,w,hw,ew⟩ := v
  have h : FiniteAtTwo Q := by
    intro x hx
    rw [mult_colon Q a,Ne,ENat.add_eq_top,not_or]
    exact ⟨hu x hx,hv x hx⟩
  refine ⟨h,z+w,by rw [map_add,hz,hw,add_zero],fun x => ?_⟩
  rw [Finsupp.add_apply,ez,ew,weight_colon Q a h]

theorem null_quotient (Q : Ideal R) (a : R)
    (u : Null Q) (v : Null (Q.colon {a})) : Null (Q ⊔ Ideal.span {a}) := by
  obtain ⟨hu,z,hz,ez⟩ := u
  obtain ⟨_,w,hw,ew⟩ := v
  refine ⟨(finite_parts a hu).2,z-w,by rw [map_sub,hz,hw,sub_zero],fun x => ?_⟩
  rw [Finsupp.sub_apply,ez,ew,weight_colon Q a hu,add_sub_cancel_left]

theorem null_colon (Q : Ideal R) (a : R)
    (u : Null Q) (v : Null (Q ⊔ Ideal.span {a})) : Null (Q.colon {a}) := by
  obtain ⟨hu,z,hz,ez⟩ := u
  obtain ⟨_,w,hw,ew⟩ := v
  refine ⟨(finite_parts a hu).1,z-w,by rw [map_sub,hz,hw,sub_zero],fun x => ?_⟩
  rw [Finsupp.sub_apply,ez,ew,weight_colon Q a hu,add_sub_cancel_right]

#print axioms null_top
#print axioms weight_colon
#print axioms null_add
#print axioms null_quotient
#print axioms null_colon

/-! ## 高さ二の素イデアルと H4 の素サイクル -/

theorem mult_away {I : Ideal R} (x : PrimeSpectrum R) (h : ¬ I ≤ x.asIdeal) :
    mult I x = 0 := by
  obtain ⟨b,hb,hx⟩ := Set.not_subset.mp h
  let A := Localization.AtPrime x.asIdeal
  have u := IsLocalization.map_units A (⟨b,hx⟩ : x.asIdeal.primeCompl)
  have e := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (algebraMap R A) hb) u
  rw [mult_at,e]
  simp

theorem mult_self (x : PrimeSpectrum R) : mult x.asIdeal x = 1 := by
  let A := Localization.AtPrime x.asIdeal
  rw [mult_at,IsLocalization.AtPrime.map_eq_maximalIdeal x.asIdeal A, ← Module.length_quotient]
  have : IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨IsLocalRing.maximalIdeal A,inferInstance,⟨LinearEquiv.refl _ _⟩⟩
  exact Module.length_eq_one (R:=A) (M:=A ⧸ IsLocalRing.maximalIdeal A)

theorem prime_zero (x : Spec (.of R)) (hx : Order.coheight x = 2)
    (h : Null x.asIdeal) (m : ℤ) : prime m x = 0 := by
  obtain ⟨_,z,hz,eq⟩ := h
  have e : z = Finsupp.single x 1 := by
    ext y
    rw [eq,weight]
    by_cases he : y = x
    · subst y
      rw [if_pos hx,mult_self,Finsupp.single_eq_same]
      simp
    rw [Finsupp.single_eq_of_ne he]
    split
    · rename_i hy
      have no : ¬ x.asIdeal ≤ y.asIdeal := by
        intro le
        have lt : x.asIdeal < y.asIdeal := lt_of_le_of_ne le fun t => he (PrimeSpectrum.ext t.symm)
        have w := Ideal.height_add_one_le_of_lt_of_isPrime lt
        rw [idealHeight_eq_coheight,idealHeight_eq_coheight,hx,hy] at w
        norm_num at w
      rw [mult_away y no]
      simp
    rfl
  rw [e] at hz
  exact (congrArg (reduce m) hz).trans (map_zero _)

#check prime_zero
#print axioms mult_away
#print axioms mult_self
#print axioms prime_zero
end H4.Tower.CodimTwo
end
