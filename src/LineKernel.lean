import LineIndep
import UniKernel
import PencilPivot

/-!
# A codimension-one point avoids the base locus of a clean pencil
-/

namespace Kap15.Line
open Subform MvPolynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem eval_split (y : Fin 14 → L) (p : Poly14 F) :
    Polynomial.eval₂ (aeval (R := F) (fun i : Fin 13 => y i.succ)).toRingHom
      (y 0) (finSuccEquiv F 13 p) = aeval y p := by
  let f := (aeval (R := F) (fun i : Fin 13 => y i.succ)).toRingHom
  have h : (Polynomial.eval₂RingHom f (y 0)).comp (finSuccEquiv F 13).toRingEquiv.toRingHom =
      (aeval y).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change Polynomial.eval₂ f (y 0) (finSuccEquiv F 13 (C r)) = aeval y (C r)
      have he : finSuccEquiv F 13 (C r) = Polynomial.C (C r) := by
        rw [finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]
      rw [he,Polynomial.eval₂_C,aeval_C]
      exact aeval_C _ _
    · intro i
      change Polynomial.eval₂ f (y 0) (finSuccEquiv F 13 (X i)) = aeval y (X i)
      induction i using Fin.cases with
      | zero => rw [finSuccEquiv_X_zero,Polynomial.eval₂_X,aeval_X]
      | succ i =>
        rw [finSuccEquiv_X_succ,Polynomial.eval₂_C,aeval_X]
        exact aeval_X _ _
  exact DFunLike.congr_fun h p

theorem kernel_dvd {y : Fin 14 → L} (hy : 13 ≤ rk F (Set.range y)) {p q : Poly14 F}
    (hp : Prime p) (hpy : aeval y p = 0) (hqy : aeval y q = 0) : p ∣ q := by
  obtain ⟨e,he⟩ := omit_one hy
  let f := (aeval (R := F) (fun i : Fin 13 => y (e i.succ))).toRingHom
  let s := (renameEquiv F e.symm).trans (finSuccEquiv F 13)
  have heval (a : Poly14 F) : Polynomial.eval₂ f (y (e 0)) (s a) = aeval y a := by
    change Polynomial.eval₂ (aeval (R := F) (fun i : Fin 13 => (y ∘ e) i.succ)).toRingHom
      ((y ∘ e) 0) (finSuccEquiv F 13 (renameEquiv F e.symm a)) = _
    rw [eval_split,renameEquiv_apply,aeval_rename,Function.comp_assoc,
      Equiv.self_comp_symm,Function.comp_id]
  have hd : s p ∣ s q := uni_kernel f he _ (hp.irreducible.map s)
    ((heval p).trans hpy) ((heval q).trans hqy)
  simpa only [AlgEquiv.symm_apply_apply] using map_dvd s.symm hd

theorem prime_in_kernel {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (f : R →+* L) {q : R} (hq : q ≠ 0) (h : f q = 0) :
    ∃ p : R, Prime p ∧ f p = 0 := by
  induction q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hq rfl).elim
  | h₂ a ha => exact ((ha.map f).ne_zero h).elim
  | h₃ a p ha hp ih =>
    rw [map_mul] at h
    rcases mul_eq_zero.mp h with he|he
    · exact ⟨p,hp,he⟩
    · exact ih ha he

theorem clean_nonzero {y : Fin 14 → L} (hy : 13 ≤ rk F (Set.range y))
    {P : Poly14 F} {U V : Fin 15 → Poly14 F}
    (hc : Clean P U V) {z : L} (hz : z^2 = -aeval y P) :
    ∃ i, aeval y (U i) + z * aeval y (V i) ≠ 0 := by
  by_contra! h
  have he (i j) : aeval y (mixed P U V i j) = 0 := by
    rw [mixed,map_add,map_mul,map_mul,map_mul,eq_neg_of_add_eq_zero_left (h i),
      eq_neg_of_add_eq_zero_left (h j),←neg_eq_iff_eq_neg.mpr hz]
    ring
  obtain ⟨i,j,hij⟩ := hc (X 0) X_prime
  have h0 : mixed P U V i j ≠ 0 := fun h' => hij (by rw [h'];exact dvd_zero _)
  obtain ⟨p,hp,hpy⟩ := prime_in_kernel (aeval y).toRingHom h0 (he i j)
  obtain ⟨k,l,hkl⟩ := hc p hp
  exact hkl (kernel_dvd hy hp hpy (he k l))

end Kap15.Line
