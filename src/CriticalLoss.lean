import GrowthFive
import FlagDescent
import MatrixOnly

/-! The parity levels that would have to be crossed before the first
loss of anisotropy. The conic comparison enters only in the two side
conditions; it is unnecessary for the first occurrence of a failure. -/
namespace Kap15.Hilbert
open KaplanskyUInvariant

def LineRules : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (b : Fin 16 → F)
    [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)], Aniso b → PlaneLineRule b

def ParityLoss (k : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : CharZero F) (f : K₀ →+* F) (b : Fin 16 → F)
    (_ : Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)),
    let a := coeff f
    let a' := fun i => algebraMap F (Quad b) (a i)
    Reached F f ∧ Aniso b ∧ MatrixCase a ∧ MatrixCase a' ∧
    GrowthParity k a ∧ ¬ GrowthParity k a'

def CriticalLoss (k : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : CharZero F) (f : K₀ →+* F) (b : Fin 16 → F)
    (_ : Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)),
    let a := coeff f
    let a' := fun i => algebraMap F (Quad b) (a i)
    Reached F f ∧ Aniso b ∧ MatrixCase a ∧ MatrixCase a' ∧
    GrowthParity k a ∧ ¬ GrowthParity k a' ∧
    (k < 5 → ¬ GrowthParity (k+1) a) ∧
    (0 < k → GrowthParity (k-1) a')

variable {k : ℕ}

set_option maxHeartbeats 1800000 in
theorem parity_all (hk : k ≤ 5) (hn : ¬ ParityLoss k)
    {F : Type} [Field F] {f : K₀ →+* F} (h : Reached F f) :
    GrowthParity k (coeff f) := by
  induction h with
  | base =>
    have hd : NoZeroDivisors (EvenAlg (coeff (RingHom.id K₀))) := Seed.generic_even_division 15
    exact parity_division (coeff_ne (RingHom.id K₀)) hd k
  | @extend F iF f hist b hb hsq ih =>
    have := charZero_stage f
    have hb' := anisotropic_coeff_ne_zero b hb
    let g := (algebraMap F (Quad b)).comp f
    have : CharZero (Quad b) := charZero_stage g
    rcases index_tower hist with h1|h1
    · exact (growth_five (coeff_ne f) hb' h1).lower hk
    rcases index_tower (Reached.extend hist b hb) with h2|h2
    · exact parity_division (coeff_ne g) h2 k
    by_contra he
    exact hn ⟨F,iF,inferInstance,f,b,hsq,hist,hb,h1,h2,ih,he⟩

theorem parity_loss (hk : k ≤ 5) (h : FirstLoss) : ParityLoss k := by
  by_contra hn
  apply (no_first_loss_iff.mpr ?_) h
  exact fun _ _ _ hist => (parity_all hk hn hist).aniso

theorem ParityLoss.critical (h : ParityLoss k) (line : LineRules) (hk : k ≤ 5) :
    CriticalLoss k := by
  obtain ⟨F,iF,cF,f,b,hb,hist,han,h1,h2,ha,ha'⟩ := h
  refine ⟨F,iF,cF,f,b,hb,hist,han,h1,h2,ha,ha',?_,?_⟩
  · intro hl hh
    exact ha' (flag_descent (line F b han) hl (coeff_ne f) (index_tower hist) han hh)
  · intro hl
    cases k with
    | zero => omega
    | succ k =>
      exact flag_descent (line F b han) hk (coeff_ne f) (index_tower hist) han ha

theorem critical_loss (line : LineRules) (hk : k ≤ 5) (h : FirstLoss) : CriticalLoss k :=
  (parity_loss hk h).critical line hk

end Kap15.Hilbert

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
open Kap15 Kap15.Hilbert

set_option maxHeartbeats 1500000 in
theorem h4_of_aniso (h : ∀ (F : Type) [Field F] (f : K₀ →+* F), Reached F f → Aniso (coeff f)) :
    H4 := by
  unfold H4
  intro R₀ K₀ a₀ Mat Reach F _ _ p a history ha hm b hb R P U V he ho
  have hr : Reached F p := history (fun E _ f => Reached E f) Reached.base
    (fun E iE g prior c hc hn => @Reached.extend E iE g prior c hc hn)
  have hp : ¬ Pencil a b := by
    have := notSquare hb
    exact fun hh => hh.not_aniso hb (h _ _ (Reached.extend hr b hb))
  change MvPolynomial.C (b (Fin.castSucc (Fin.last 14))) * normPoly a U =
    chartPoly b * normPoly a V at he
  have hV : normPoly a V = 0 := by
    by_contra hv
    have hU : normPoly a U ≠ 0 := by
      intro h
      rw [h,mul_zero] at he
      exact mul_ne_zero (chart_ne hb) hv he.symm
    exact hp ⟨U,V,hU,hv,he,ho⟩
  rw [hV,mul_zero] at he
  have hU := (mul_eq_zero.mp he).resolve_left
    (MvPolynomial.C_ne_zero.mpr (anisotropic_coeff_ne_zero b hb _))
  exact ⟨aniso_polynomial ha U hU,aniso_polynomial ha V hV⟩

theorem h4_of_no_parity_loss {k : ℕ} (hk : k ≤ 5) (h : ¬ ParityLoss k) : H4 :=
  h4_of_aniso fun _ _ _ hist => (parity_all hk h hist).aniso

theorem h4_of_no_critical_loss {k : ℕ} (line : LineRules) (hk : k ≤ 5)
    (h : ¬ CriticalLoss k) : H4 :=
  h4_of_no_parity_loss hk fun hl => h (hl.critical line hk)

theorem fifteen_of_no_parity_loss {k : ℕ} (hk : k ≤ 5) (h : ¬ ParityLoss k) :
    type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen :=
  of_last (h4_of_no_parity_loss hk h)

#print axioms Kap15.Hilbert.parity_loss
#print axioms Kap15.Hilbert.critical_loss
#print axioms h4_of_no_critical_loss
#print axioms fifteen_of_no_parity_loss
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
