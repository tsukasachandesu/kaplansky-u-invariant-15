import Mathlib

/-! An extension of degree two modulo four embeds in a quadratic extension
of an odd-degree field. This keeps the quadratic factor visible without
requiring the original field extension to be normal. -/

namespace Kap15
open IntermediateField Module

theorem power_two_rank {u v n e : ℕ} (hu : ¬2 ∣ u) (hv : ¬2 ∣ v)
    (hn : n % 4 = 2) (he : u * 2^e = v*n) : 2^e = 2 := by
  have he' : (v*n)%4 = 2 := by
    rw [Nat.mul_mod, hn]
    omega
  rw [← he] at he'
  match e with
  | 0 => simp at he'; omega
  | 1 => rfl
  | e + 2 =>
    have hd : 4 ∣ u * 2^(e+2) :=
      dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 2 ≤ e + 2)) u
    exact False.elim (by have := Nat.mod_eq_zero_of_dvd hd; omega)

variable {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

set_option maxHeartbeats 1000000 in
theorem quad_over_odd_in {N : Type} [Field N] [Algebra F N] [FiniteDimensional F N]
    [IsGalois F N] (g : L →ₐ[F] N) (hd : finrank F L % 4 = 2) :
    ∃ (K M : Type) (_ : Field K) (_ : Field M) (_ : Algebra F K) (_ : Algebra K M)
      (_ : FiniteDimensional F K) (_ : FiniteDimensional K M) (f : L →+* M),
      Odd (finrank F K) ∧ finrank K M = 2 ∧
      ∀ x : F, f (algebraMap F L x) = algebraMap K M (algebraMap F K x) := by
  let H := g.fieldRange.fixingSubgroup
  let P : Sylow 2 H := Classical.arbitrary _
  let R := P.toSubgroup.map H.subtype
  obtain ⟨Q,hq⟩ := (P.isPGroup'.map H.subtype).exists_le_sylow
  let K := fixedField Q.toSubgroup
  let M := fixedField R
  have hr : R ≤ H := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hk : K ≤ M := fixedField_le hq
  have hm : g.fieldRange ≤ M := (IsGalois.fixedField_fixingSubgroup g.fieldRange).ge.trans
    (fixedField_le hr)
  let i := inclusion hk
  letI : Algebra K M := i.toAlgebra
  letI : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  letI : IsScalarTower K M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : L →ₐ[F] M := g.codRestrict M.toSubalgebra (fun x => hm ⟨x,rfl⟩)
  haveI : FiniteDimensional K M := FiniteDimensional.right F K M
  have hi : finrank F K = Q.index := by
    rw [finrank_eq_fixingSubgroup_index,show K = fixedField Q.toSubgroup from rfl,
      fixingSubgroup_fixedField]
  have hj : finrank F M = P.index * finrank F L := by
    rw [finrank_eq_fixingSubgroup_index,show M = fixedField R from rfl,
      fixingSubgroup_fixedField]
    unfold R
    rw [Subgroup.index_map_subtype,g.equivFieldRange.toLinearEquiv.finrank_eq,
      finrank_eq_fixingSubgroup_index]
  have ht : finrank K N = Nat.card Q := finrank_fixedField_eq_card Q.toSubgroup
  obtain ⟨m,he⟩ := IsPGroup.iff_card.mp Q.isPGroup'
  have hdv : finrank K M ∣ 2^m :=
    ⟨finrank M N,he.symm.trans (ht.symm.trans (finrank_mul_finrank K M N).symm)⟩
  obtain ⟨e,_,hp⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdv
  refine ⟨K,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,f.toRingHom,?_,?_,?_⟩
  · rw [hi,Nat.odd_iff]
    have := Q.not_dvd_index
    omega
  · have eq := (finrank_mul_finrank F K M).trans hj
    rw [hi,hp] at eq
    exact hp.trans (power_two_rank Q.not_dvd_index P.not_dvd_index hd eq)
  · intro x
    exact (f.commutes x).trans (IsScalarTower.algebraMap_apply F K M x)

theorem quad_over_odd [CharZero F] (hd : finrank F L % 4 = 2) :
    ∃ (K M : Type) (_ : Field K) (_ : Field M) (_ : Algebra F K) (_ : Algebra K M)
      (_ : FiniteDimensional F K) (_ : FiniteDimensional K M) (f : L →+* M),
      Odd (finrank F K) ∧ finrank K M = 2 ∧
      ∀ x : F, f (algebraMap F L x) = algebraMap K M (algebraMap F K x) := by
  let g : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let N := normalClosure F L (AlgebraicClosure F)
  let e : L →ₐ[F] N := (normalClosure.algHomEquiv F L (AlgebraicClosure F)).symm g
  exact quad_over_odd_in e hd

end Kap15
