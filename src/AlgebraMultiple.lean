import FiniteModel

/-! Generalize Kap15.Curve.algebra_parity from FiniteParity to an
arbitrary modulus. Use this on the specialized free algebra. -/

namespace Kap15.Specializes
open Module
variable {d : ℕ} {E A : Type} [Field E] [CommRing A] [Algebra E A]

theorem length_multiple (h : ∀ I : Ideal A, I.IsMaximal → d ∣ finrank E (A ⧸ I))
    {M : Type} [AddCommGroup M] [Module A M] (hl : IsFiniteLength A M) :
    ∀ [Module E M] [IsScalarTower E A M] [FiniteDimensional E M], d ∣ finrank E M := by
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

theorem algebra_multiple [FiniteDimensional E A]
    (h : ∀ (K : Type) [Field K] [Algebra E K] [FiniteDimensional E K],
      (A →ₐ[E] K) → d ∣ finrank E K) : d ∣ finrank E A := by
  have hl : IsFiniteLength A A := isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower E inferInstance,isArtinian_of_tower E inferInstance⟩
  refine length_multiple (E := E) (A := A) ?_ hl
  intro I hI
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  exact h _ (Ideal.Quotient.mkₐ E I)



open scoped TensorProduct

set_option maxHeartbeats 850000 in
theorem finite_test {F K L : Type} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F E] [Algebra K L] [FiniteDimensional K L]
    (h : Specializes F K E) (t : Set L) (ht : t.Finite)
    (test : ∀ (B M : Type) [CommRing B] [Field M] [Algebra E M] [FiniteDimensional E M],
      ∀ (i : F →+* B) (j : B →+* L) (p : B →+* M),
      Function.Injective j → t ⊆ Set.range j →
      (∀ c, j (i c) = algebraMap K L (algebraMap F K c)) →
      (∀ c, p (i c) = algebraMap E M (algebraMap F E c)) → d ∣ finrank E M) :
    d ∣ finrank K L := by
  obtain ⟨A,ev,B,hB,⟨b⟩⟩ := h.finite_model t ht
  let : Algebra A E := ev.toAlgebra
  let R := E ⊗[A] B
  let g : B →ₐ[A] R := Algebra.TensorProduct.includeRight
  have hr : finrank E R = finrank K L := by
    rw [Module.finrank_eq_card_basis (b.baseChange E),Fintype.card_fin]
  have : Module.Finite E R := Module.Finite.of_basis (b.baseChange E)
  rw [← hr]
  apply algebra_multiple
  intro M _ _ _ f
  let i := (algebraMap A B).comp (algebraMap F A)
  let j : B →+* L := B.val.toRingHom
  refine test B M i j (f.toRingHom.comp g.toRingHom) Subtype.val_injective ?_ (fun _ => rfl) ?_
  · intro z hz
    exact ⟨⟨z,hB hz⟩,rfl⟩
  · intro c
    change f (g (algebraMap A B (algebraMap F A c))) = _
    rw [g.commutes,IsScalarTower.algebraMap_apply A E R,f.commutes]
    exact congrArg (algebraMap E M) (ev.commutes c)

end Kap15.Specializes
