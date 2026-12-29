import SmallPlanes
import Component
import CentralRank

/-!
# Recover a division even algebra from its normalized generators

Only the injectivity of a representation of a full even-length frame
is required, so no general simple-algebra theorem is needed.
-/
namespace Kap15
open Module CliffordAlgebra Index Nine
variable {F A : Type} [Field F] [Ring A] [Algebra F A] {n m : ℕ}

theorem ratio_frame {c : F} (hc : c ≠ 0) {a : Fin (m+1) → F}
    (ha : ∀ i, a i ≠ 0) (g : Fin (m+1) → A)
    (hs : ∀ i, g i*g i = algebraMap F A (c*a i))
    (ht : ∀ i j, i ≠ j → g i * g j = -(g j*g i))
    (D : Subalgebra F A) (hm : ∀ i : Fin m, g 0 * g i.succ ∈ D) :
    Frame (A := D) (fun i : Fin m => -(a 0)⁻¹ * a i.succ) := by
  let r := (c*a 0)⁻¹
  let u (i : Fin m) := g 0 * g i.succ
  have hp (i j : Fin m) : u i * u j =
      -algebraMap F A (c*a 0) * (g i.succ * g j.succ) := by
    change g 0 * g i.succ * (g 0 * g j.succ) = _
    rw [mul_assoc,←mul_assoc (g i.succ),ht _ _ (Fin.succ_ne_zero _),neg_mul,mul_neg,
      ←mul_assoc,←mul_assoc,hs,neg_mul,mul_assoc]
  refine ⟨fun i => ⟨r • u i,D.smul_mem (hm i) r⟩,?_,?_⟩
  · intro i
    apply Subtype.ext
    change (r • u i) * (r • u i) = algebraMap F A (-(a 0)⁻¹ * a i.succ)
    rw [smul_mul_smul_comm,hp,hs,Algebra.smul_def,←map_neg,← map_mul,←map_mul]
    congr 1
    unfold r
    have h0 := ha 0
    field_simp
  · intro i j hij
    apply Subtype.ext
    change (r • u i) * (r • u j) = - ((r • u j) * (r • u i))
    rw [smul_mul_smul_comm,smul_mul_smul_comm,hp,hp,ht _ _ (fun h => hij (Fin.succ_injective _ h)),
      mul_neg,smul_neg]

theorem division_of_frame [NeZero (2:F)] [Nontrivial A] [FiniteDimensional F A]
    [NoZeroDivisors A] {a : Fin (2*n+1) → F} (ha : ∀ i, a i ≠ 0)
    (hf : Frame (A := A) (fun i : Fin (2*n) => -(a 0)⁻¹ * a i.succ)) :
    NoZeroDivisors (OddEven (n := n) a) := by
  let : Invertible (2:F) := invertibleOfNonzero (NeZero.ne _)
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
  exact Function.Injective.noZeroDivisors v.rangeRestrict hinj (map_zero _) (map_mul _)

end Kap15
#print axioms Kap15.division_of_frame

