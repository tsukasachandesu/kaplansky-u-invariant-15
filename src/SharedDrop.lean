import FrameDomain
import ExactDrop

/-!
# Two division cases which drop at the same step coincide

The fourteen normalized generators already give a full matrix-size
presentation. The Clifford universal property and the rank bound give
an isomorphism without a classification of simple algebras.
-/
namespace Kap15
open Module CliffordAlgebra Index Nine
variable {F A : Type} [Field F] [NeZero (2:F)] [Ring A] [Algebra F A]
  {a b : Fin 15 → F} {s : Fin 16 → F}

theorem frame_equiv [Nontrivial A] [FiniteDimensional F A] (ha : ∀ i, a i ≠ 0)
    (hA : finrank F A = 16384)
    (hf : Frame (A := A) (fun i : Fin 14 => -(a 0)⁻¹ * a i.succ)) :
    Nonempty (EvenAlg a ≃ₐ[F] A) := by
  let n : ℕ := 7
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  let w (i : Fin (2*n)) := -(a 0)⁻¹ * a i.succ
  have hw (i) : w i ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (ha _))) (ha _)
  obtain ⟨g,hs,ht⟩ := hf
  let e := removeLine (neg_ne_zero.mpr (inv_ne_zero (ha 0))) (diagonalIsometry a (ha 0))
  let f : CliffordAlgebra (Diag w) →ₐ[F] A :=
    CliffordAlgebra.lift _ ⟨letters g,letters_square hs ht⟩
  let v := f.comp e.toAlgHom
  have hmem (i) : g i ∈ v.range := by
    let x := ι (Diag w) (Pi.single i 1)
    refine ⟨e.symm x,?_⟩
    change f (e (e.symm x)) = _
    rw [e.apply_symm_apply]
    change (CliffordAlgebra.lift _ _) (ι (Diag w) _) = _
    rw [CliffordAlgebra.lift_ι_apply]
    change (∑ j, (Pi.single i 1 : Fin (2*n) → F) j • g j) = g i
    simp [Pi.single_apply]
  have hin : 2^(2*n) ≤ finrank F v.range := by
    by_contra! h
    apply no_frame_below_pow (K := F) (A := v.range) (I := Fin (2*n))
      (by simp) (by simpa using h) w hw
    refine ⟨fun i => ⟨g i,hmem i⟩,?_,?_⟩
    · intro i;rw [pow_two];exact Subtype.ext (hs i)
    · intro i j h;exact Subtype.ext (ht i j h)
  obtain ⟨hf,hr,_⟩ := cliffordEven_finrank_and_center (n := n) a ha
  have he : finrank F (even (Diag a)) = finrank F v.range := by
    apply le_antisymm
    · rw [show finrank F (even (Diag a)) = 4^n from hr,show (4:ℕ) = 2^2 by rfl,←pow_mul]
      exact hin
    · exact v.toLinearMap.finrank_range_le
  have hinj : Function.Injective v.rangeRestrict.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr v.rangeRestrict_surjective
  have hi : Function.Injective v.toLinearMap :=
    fun x y h => hinj (Subtype.ext h)
  have he' : finrank F (even (Diag a)) = finrank F A := hr.trans hA.symm
  have hs' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he').mp hi
  exact ⟨AlgEquiv.ofBijective v ⟨hi,hs'⟩⟩

noncomputable def Drop.initial (s : Fin 16 → F) : Fin 15 → F :=
  Fin.cons (-1) (fun i : Fin 14 => Drop.weights s i.succ)

theorem Drop.equiv_of_frame (ha : ∀ i, a i ≠ 0) (hs : ∀ i, s i ≠ 0)
    (h : Frame (A := EvenAlg a) (Drop.weights s)) :
    Nonempty (EvenAlg (Drop.initial s) ≃ₐ[F] EvenAlg a) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  have : Nontrivial (EvenAlg a) := Module.nontrivial_of_finrank_pos
    (R := F) (by rw [show finrank F (EvenAlg a) = 16384 from hr];decide)
  have hi : ∀ i, Drop.initial s i ≠ 0 := by
    intro i
    cases i using Fin.cases
    · exact neg_ne_zero.mpr one_ne_zero
    · rename_i i
      exact Drop.weights_ne hs i.succ
  apply frame_equiv hi hr
  obtain ⟨g,hg,ho⟩ := h
  refine ⟨fun i => g i.succ, ?_, fun i j ne => ho _ _ (fun e => ne (Fin.succ_injective _ e))⟩
  intro i
  simpa only [Drop.initial, Fin.cons_zero, Fin.cons_succ, inv_neg,inv_one,neg_neg,one_mul]
    using hg i.succ

theorem Drop.same_step (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hs : ∀ i, s i ≠ 0)
    (h : Frame (A := EvenAlg a) (Drop.weights s))
    (h' : Frame (A := EvenAlg b) (Drop.weights s)) :
    Nonempty (EvenAlg a ≃ₐ[F] EvenAlg b) := by
  obtain ⟨e⟩ := Drop.equiv_of_frame ha hs h
  obtain ⟨f⟩ := Drop.equiv_of_frame hb hs h'
  exact ⟨e.symm.trans f⟩

end Kap15
#print axioms Kap15.Drop.same_step

