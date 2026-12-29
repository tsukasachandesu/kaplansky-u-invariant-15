import H4Eq8McCoy
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Polynomial.Quotient

/-! # A single additional ratio in a field-valued chart

Keep track of the actual evaluation map. Abstract freeness of rank two would
not determine the equation of the specified closed immersion.
-/
open Polynomial
namespace H4.LM.Corrected.Pencil.Equation
set_option autoImplicit false
set_option relaxedAutoImplicit false
variable {k A B L : Type} [Field k] [CommRing A] [CommRing B] [Field L]
    [Algebra k A] [Algebra k B] [Algebra k L]

/-- The image subalgebra determines the presentation, including the image of each polynomial. -/
theorem presentation (i : A →ₐ[k] L) (j : B →ₐ[k] L) (hj : Function.Injective j)
    (z : L) (gen : j.range = Algebra.adjoin k (Set.range i ∪ {z})) :
    ∃ e : (A[X] ⧸ RingHom.ker (eval₂RingHom i.toRingHom z)) ≃ₐ[k] B,
      ∀ p, j (e (Ideal.Quotient.mk _ p)) = eval₂ i.toRingHom z p := by
  let f := eval₂AlgHom i z (fun _ => Commute.all _ _)
  have eq : f.range = j.range := by
    rw [gen]
    apply le_antisymm
    · rintro _ ⟨p,rfl⟩
      change f p ∈ _
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
        apply mul_mem
        · change eval₂ i.toRingHom z (C a) ∈ _
          rw [eval₂_C]
          exact Algebra.subset_adjoin (Or.inl ⟨a,rfl⟩)
        · apply pow_mem
          change eval₂ i.toRingHom z X ∈ _
          rw [eval₂_X]
          exact Algebra.subset_adjoin (Or.inr rfl)
    · apply Algebra.adjoin_le
      rintro y (⟨a,rfl⟩ | h)
      · exact ⟨C a, eval₂_C _ _⟩
      · obtain rfl : y = z := h
        exact ⟨X, eval₂_X _ _⟩
  let g := (Subalgebra.equivOfEq _ _ eq).trans (AlgEquiv.ofInjective j hj).symm
  let v := g.toAlgHom.comp f.rangeRestrict
  have surj : Function.Surjective v := g.surjective.comp f.rangeRestrict_surjective
  have ev (p : A[X]) : j (v p) = eval₂ i.toRingHom z p := by
    let e := AlgEquiv.ofInjective j hj
    let y := Subalgebra.equivOfEq _ _ eq (f.rangeRestrict p)
    exact congrArg Subtype.val (e.apply_symm_apply y)
  have ker : RingHom.ker (eval₂RingHom i.toRingHom z) = RingHom.ker v := by
    ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, coe_eval₂RingHom, ← ev, ← map_zero j, hj.eq_iff]
  refine ⟨(Ideal.quotientEquivAlgOfEq k ker).trans (Ideal.quotientKerAlgEquivOfSurjective surj), ?_⟩
  intro p
  exact ev p

variable {i : A →+* L} {z : L} {w : A}

theorem contraction (hi : Function.Injective i) (hw : i w = z ^ 2) :
    Ideal.comap (expand A 2) (RingHom.ker (eval₂RingHom i z)) = Ideal.span {X - C w} := by
  have e : (eval₂RingHom i z).comp (expand A 2).toRingHom = i.comp (evalRingHom w) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp [hw]
  change RingHom.ker ((eval₂RingHom i z).comp (expand A 2).toRingHom) = _
  rw [e, RingHom.ker_comp_of_injective _ hi, ker_evalRingHom]

theorem double_chart [IsDomain A] (hi : Function.Injective i) (hw : i w = z ^ 2) (hz : z ≠ 0)
    (h : let J := RingHom.ker (eval₂RingHom i z)
         Ideal.map (expand A 2) (Ideal.comap (expand A 2) J) = J) :
    Defines i z (X ^ 2 - C w) ∧ Defines i z⁻¹ (1 - C w * X ^ 2) := by
  dsimp only at h
  rw [contraction hi hw, Ideal.map_span, Set.image_singleton, map_sub, expand_X, expand_C] at h
  have hd : Defines i z (X ^ 2 - C w) := h.symm
  have hr := hd.inverse hz
  rw [natDegree_X_pow_sub_C, reflect_sub, reflect_C, reflect_monomial, revAt_le le_rfl,
    Nat.sub_self, pow_zero] at hr
  exact ⟨hd,hr⟩

#print axioms presentation
#print axioms contraction
#print axioms double_chart
end H4.LM.Corrected.Pencil.Equation
