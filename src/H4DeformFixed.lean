import H4DeformParity
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Tactic.NormNum

/-! # Smoothness of affine fixed schemes by averaging square-zero lifts -/
namespace H4.LM.Corrected.Pencil.Parity
variable {k A B : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The two-lift case of Stacks `SquareZeroLift.affineCombination`. -/
theorem average (I : Ideal B) (hI : I ^ 2 = ⊥) (f g : A →ₐ[k] B)
    (e : ∀ a, f a - g a ∈ I) :
    ∃ u : A →ₐ[k] B, ∀ a, (2:B) * u a = f a + g a := by
  let c := algebraMap k B (2⁻¹)
  have h : (2 : B) * c = 1 := by
    rw [show (2:B) = algebraMap k B 2 from (map_ofNat _ _).symm]
    unfold c
    rw [← map_mul,mul_inv_cancel₀ (by norm_num : (2:k) ≠ 0),map_one]
  have hu : IsUnit (2 : B) := ⟨⟨2,c,h,(mul_comm ..).trans h⟩,rfl⟩
  let v (a : A) := c * (f a + g a)
  have hv (a : A) : 2 * v a = f a + g a := by unfold v; rw [← mul_assoc,h,one_mul]
  refine ⟨{ toFun := v, map_one' := ?_, map_mul' := ?_, map_add' := ?_, map_zero' := ?_,
            commutes' := ?_ },hv⟩
  · apply hu.mul_right_inj.mp
    rw [hv,map_one,map_one,mul_one,one_add_one_eq_two]
  · intro x y
    have hz : (f x - g x) * (f y - g y) = 0 := by
      have hm := Ideal.mul_mem_mul (e x) (e y)
      rwa [← pow_two,hI,Ideal.mem_bot] at hm
    apply hu.mul_right_inj.mp
    apply hu.mul_right_inj.mp
    rw [show 2 * (2 * (v x * v y)) = 2 * v x * (2 * v y) by ring,hv,hv,hv,map_mul,map_mul]
    linear_combination hz
  · simp [v]
  · intro x y
    apply hu.mul_right_inj.mp
    rw [mul_add,hv,hv,hv,map_add,map_add]
    abel
  · intro r
    apply hu.mul_right_inj.mp
    rw [hv,f.commutes,g.commutes,two_mul]

def fixedIdeal (τ : A →ₐ[k] A) : Ideal A := Ideal.span (Set.range fun a => a - τ a)

theorem fixed_smooth [Algebra.Smooth k A] (τ : A →ₐ[k] A) (ht : Function.Involutive τ) :
    Algebra.Smooth k (A ⧸ fixedIdeal τ) := by
  let J := fixedIdeal τ
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_,
    Algebra.FinitePresentation.of_finiteType.mp (Algebra.FiniteType.quotient k J)⟩
  intro B _ _ I hi φ
  let π := Ideal.Quotient.mkₐ k J
  let ρ := Ideal.Quotient.mkₐ k I
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.iff_comp_surjective.mp
    (inferInstance : Algebra.FormallySmooth k A) I hi (φ.comp π)
  have he (a : A) : ρ (f a) = φ (π a) := DFunLike.congr_fun hf a
  have e (a : A) : π a = π (τ a) := Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨a,rfl⟩)
  have h (a : A) : f a - (f.comp τ) a ∈ I := by
    apply Ideal.Quotient.eq.mp
    change ρ (f a) = ρ (f (τ a))
    rw [he,he,e a]
  obtain ⟨u,hu⟩ := average I hi f (f.comp τ) h
  have unit (D : Type) [CommRing D] [Algebra k D] : IsUnit (2:D) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:k) ≠ 0)).map
      (algebraMap k D)
  have kill : J ≤ RingHom.ker u.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change u (a - τ a) = 0
    rw [map_sub,sub_eq_zero]
    apply (unit B).mul_right_inj.mp
    rw [hu,hu,AlgHom.comp_apply,AlgHom.comp_apply,ht a,add_comm]
  refine ⟨Ideal.Quotient.liftₐ J u (fun a ha => kill ha),?_⟩
  ext x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective k J x
  change ρ (u a) = φ (π a)
  apply (unit (B ⧸ I)).mul_right_inj.mp
  rw [← map_ofNat ρ 2,← map_mul,hu,map_add,AlgHom.comp_apply,he,he,← e a,map_ofNat,two_mul]

#print axioms average
#print axioms fixed_smooth
end H4.LM.Corrected.Pencil.Parity
