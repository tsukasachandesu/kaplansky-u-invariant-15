import Mathlib

/-!
# Parity of a finite algebra from the degrees of its residue fields

A composition series as a module over the algebra has simple factors
isomorphic to residue fields. Restriction of scalars adds their dimensions.
-/

namespace Kap15.Curve
open Module
variable {E A : Type} [Field E] [CommRing A] [Algebra E A]

theorem length_parity (h : ∀ I : Ideal A, I.IsMaximal → 2 ∣ finrank E (A ⧸ I))
    {M : Type} [AddCommGroup M] [Module A M] (hl : IsFiniteLength A M) :
    ∀ [Module E M] [IsScalarTower E A M] [FiniteDimensional E M], 2 ∣ finrank E M := by
  induction hl with
  | of_subsingleton => intro mE tower finite; rw [Module.finrank_zero_of_subsingleton]; exact dvd_zero _
  | @of_simple_quotient M _ _ N hs _ ih =>
    intro mE tower finite
    obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
    have he : finrank E (M ⧸ (N.restrictScalars E)) = finrank E (A ⧸ I) :=
      (e.restrictScalars E).finrank_eq
    rw [← (N.restrictScalars E).finrank_quotient_add_finrank,he]
    have hf : FiniteDimensional E N := inferInstanceAs (FiniteDimensional E (N.restrictScalars E))
    exact dvd_add (h I hI) ih

theorem algebra_parity [FiniteDimensional E A]
    (h : ∀ (K : Type) [Field K] [Algebra E K] [FiniteDimensional E K],
      (A →ₐ[E] K) → 2 ∣ finrank E K) : 2 ∣ finrank E A := by
  have hl : IsFiniteLength A A := isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower E inferInstance,isArtinian_of_tower E inferInstance⟩
  refine length_parity (E := E) (A := A) ?_ hl
  intro I hI
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  exact h _ (Ideal.Quotient.mkₐ E I)

end Kap15.Curve
