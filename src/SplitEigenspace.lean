import PlanePower

/-!
# Halving a Clifford annihilator by a signed volume element
-/
noncomputable section
namespace Kap15.Block
open Module
variable {E M : Type} [Field E] [AddCommGroup M] [Module E M]
    {μ : E} {S J : End E M}

def signedKer (S : End E M) (μ : E) := LinearMap.ker (S - μ • LinearMap.id)

theorem mem_signed {v : M} : v ∈ signedKer S μ ↔ S v = μ • v := by
  simp [signedKer,sub_eq_zero]

theorem signed_le [FiniteDimensional E M] (hi : Function.Injective J)
    (ha : ∀ x, S (J x) = -J (S x)) (t : E) :
    finrank E (signedKer S t) ≤ finrank E (signedKer S (-t)) := by
  have he : (signedKer S t).map J ≤ signedKer S (-t) := by
    rintro _ ⟨v,hv,rfl⟩
    rw [mem_signed,ha,mem_signed.mp hv,map_smul,neg_smul]
  rw [((signedKer S t).equivMapOfInjective J hi).finrank_eq]
  exact Submodule.finrank_mono he

theorem signed_half [NeZero (2:E)] [FiniteDimensional E M] (hμ : μ ≠ 0)
    (hs : ∀ x, S (S x) = (μ*μ) • x)
    (hi : Function.Injective J) (ha : ∀ x, S (J x) = -J (S x)) :
    2 * finrank E (signedKer S μ) = finrank E M := by
  have he : finrank E (signedKer S μ) = finrank E (signedKer S (-μ)) := by
    apply le_antisymm (signed_le hi ha μ)
    have he := signed_le hi ha (-μ)
    rw [neg_neg] at he
    exact he
  let L := S - μ • (LinearMap.id : End E M)
  have hr : L.range = signedKer S (-μ) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [mem_signed]
      change S (S x - μ • x) = -μ • (S x - μ • x)
      rw [map_sub,map_smul,hs,neg_smul,smul_sub,smul_smul,neg_sub]
    · intro x hx
      have h : L x = (-2*μ) • x := by
        change S x - μ • x = _
        rw [mem_signed.mp hx,neg_smul,neg_mul,neg_smul,mul_smul,two_smul,neg_add]
        abel
      have hn := mul_ne_zero (neg_ne_zero.mpr (NeZero.ne (2:E))) hμ
      refine ⟨(-2*μ)⁻¹ • x,?_⟩
      rw [map_smul,h,inv_smul_smul₀ hn]
  have ht := L.finrank_range_add_finrank_ker
  rw [hr,←he] at ht
  rw [two_mul]
  exact ht

end Kap15.Block
#print axioms Kap15.Block.signed_half
