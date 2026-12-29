/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE-Apache-2.0.
Adapted for Lean 4.33.1 from TauCeti/RingTheory/KrullDimension/FiniteType.lean
(0866f4ca, maximalHeight and dimOne). Contraction here uses going down
only in height one. The dimension calculation reuses H4.LM.dimIntegral.
-/
import H4OpenHeight
import H4LowPrimes
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section
namespace H4.Generic.Cycles.Low
open scoped nonZeroDivisors
variable {k : Type} [Field k]

private theorem maximalHeight {ι : Type*} [Finite ι]
    (M : Ideal (MvPolynomial ι k)) [M.IsMaximal] : M.height = Nat.card ι := by
  revert M
  induction ι using Finite.induction_empty_option with
  | of_equiv e H =>
    intro M _
    have := H (M.comap (MvPolynomial.renameEquiv k e).toRingEquiv)
    rwa [RingEquiv.height_comap, Nat.card_congr e] at this
  | h_empty =>
    intro M hM
    simpa using Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top
  | h_option IH =>
    rename_i α _
    intro M _
    let e := (MvPolynomial.optionEquivLeft k α).toRingEquiv
    let P := M.map (e : MvPolynomial (Option α) k →+* Polynomial (MvPolynomial α k))
    have : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have : (P.under (MvPolynomial α k)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    rw [← e.height_map M]
    change P.height = _
    rw [Polynomial.height_eq_height_add_one (P.under (MvPolynomial α k)) P,
      IH, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one]

private theorem contraction {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] [Algebra.HasGoingDown R S]
    (P : Ideal S) [P.IsPrime] (hp : P.height = 1) : (P.under R).height = 1 := by
  have hn : (⊥ : Ideal R) < P.under R := by
    have h := Ideal.IsIntegral.comap_lt_comap (R:=R) (bot_lt_iff_ne_bot.mpr (P.ne_bot_of_height_eq_one hp))
    rwa [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp
      (FaithfulSMul.algebraMap_injective R S)] at h
  refine le_antisymm ?_ ((show (1:ℕ∞) ≤ (⊥ : Ideal R).height + 1 by simp).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime hn))
  rw [← Nat.cast_one (R:=ℕ∞),Ideal.height_le_iff]
  intro q hq h
  obtain ⟨Q,hQ,_,hlo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt P h
  have hzero : Q = ⊥ := by
    apply Ideal.height_eq_zero_iff_eq_bot.mp
    have eq := (Ideal.height_add_one_le_of_lt_of_isPrime hQ).trans hp.le
    exact Order.lt_one_iff.mp ((ENat.add_one_le_iff' (by simp : (1:ℕ∞) ≠ ⊤)).mp eq)
  have he : q = ⊥ := by
    rw [Q.over_def q,hzero,Ideal.under_def,← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R S)]
  simp [he]

private theorem dimOne (k : Type) [Field k] {A : Type} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime]
    (hP : P.height = 1) : ringKrullDim (A ⧸ P) + 1 = ringKrullDim A := by
  obtain ⟨s,g,hinj,hfin⟩ := exists_integral_inj_algHom_of_fg k A
  set R := MvPolynomial (Fin s) k
  algebraize [g.toRingHom]
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  set Q := P.under R
  have hQ : Q.height = 1 := contraction P hP
  obtain ⟨f,hf⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hQ
  have hfQ : f ∈ Q := by rw [hf]; exact Ideal.mem_span_singleton_self f
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact Q.ne_bot_of_height_eq_one hQ (by simpa using hf)
  obtain ⟨M,hM,hQM⟩ := Q.exists_le_maximal Ideal.IsPrime.ne_top'
  have hMR : M.height = ringKrullDim R := by
    rw [maximalHeight,MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]
    norm_cast
  rw [H4.LM.dimIntegral R A,H4.LM.dimIntegral (R ⧸ Q) (A ⧸ P),hf,Ideal.submodule_span_eq]
  exact Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf0) hMR (hQM hfQ)


variable {A : Type} [CommRing A]

private theorem first_height {p q : PrimeSpectrum A} (h : p ⋖ q) :
    (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)).height = 1 := by
  let f := Ideal.Quotient.mk p.asIdeal
  have sur : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hp : Ideal.comap f ⊥ = p.asIdeal := by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hq : Ideal.comap f (q.asIdeal.map f) = q.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ sur, hp, sup_eq_left.mpr (show p.asIdeal ≤ q.asIdeal from h.1.le)]
  have : (q.asIdeal.map f).IsPrime := Ideal.map_isPrime_of_surjective sur
    (by rw [Ideal.mk_ker]; exact h.1.le)
  have strict {I J : Ideal (A ⧸ p.asIdeal)} (e : I < J) : I.comap f < J.comap f := by
    refine lt_of_le_not_ge (Ideal.comap_mono e.le) fun k => e.not_ge ?_
    simpa only [Ideal.map_comap_of_surjective f sur] using Ideal.map_mono (f:=f) k
  have lo : (⊥ : Ideal (A ⧸ p.asIdeal)) < q.asIdeal.map f := by
    refine lt_of_le_not_ge bot_le fun e => h.1.not_ge ?_
    change q.asIdeal ≤ p.asIdeal
    simpa only [hq,hp] using Ideal.comap_mono (f:=f) e
  refine le_antisymm ?_ ((show (1:ℕ∞) ≤ (⊥ : Ideal (A ⧸ p.asIdeal)).height + 1 by simp).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime lo))
  rw [← Nat.cast_one (R:=ℕ∞), Ideal.height_le_iff]
  intro r hr he
  have z : r = ⊥ := by
    by_contra ne
    have e₁ := strict (bot_lt_iff_ne_bot.mpr ne)
    have e₂ := strict he
    rw [hp] at e₁
    rw [hq] at e₂
    exact h.2 (show p < PrimeSpectrum.comap f ⟨r,hr⟩ from e₁) e₂
  simp [z]

section Domain
variable (k) [Algebra k A] [Algebra.FiniteType k A]
include k

private theorem dim_step {p q : PrimeSpectrum A} (h : p ⋖ q) :
    ringKrullDim (A ⧸ q.asIdeal) + 1 = ringKrullDim (A ⧸ p.asIdeal) := by
  have hle : p.asIdeal ≤ q.asIdeal := h.1.le
  have : (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hle)
  have e := dimOne k _ (first_height h)
  rwa [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle)] at e

variable [IsDomain A]

theorem dimension (p : PrimeSpectrum A) {n : ℕ} (hn : Order.height p = n) :
    ringKrullDim (A ⧸ p.asIdeal) + n = ringKrullDim A := by
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero,← p.height_eq_orderHeight,Ideal.height_eq_zero_iff_eq_bot] at hn
    rw [hn,Nat.cast_zero,add_zero]
    exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    obtain ⟨_,⟨q,hq,he⟩,hb⟩ := Order.height_eq_coe_add_one_iff.mp hn
    have h : q ⋖ p := by
      refine ⟨hq,fun r hqr hrp => ?_⟩
      exact (Order.height_strictMono hqr (by rw [he]; simp)).not_ge
        ((hb _ hrp).trans he.ge)
    rw [Nat.cast_succ,add_comm (n : WithBot ℕ∞),← add_assoc,dim_step k h,ih q he]

theorem affine_jump {p q : PrimeSpectrum A} (h : p ⋖ q) :
    q.asIdeal.height = p.asIdeal.height + 1 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I:=p.asIdeal))
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I:=q.asIdeal))
  have eq := (dimension k q (q.height_eq_orderHeight.symm.trans hn.symm)).trans
    (dimension k p (p.height_eq_orderHeight.symm.trans hm.symm)).symm
  obtain ⟨s,g,hinj,hint⟩ := exists_integral_inj_algHom_of_fg k (A ⧸ q.asIdeal)
  algebraize [g.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin s) k) (A ⧸ q.asIdeal) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  rw [← dim_step k h, H4.LM.dimIntegral (MvPolynomial (Fin s) k) (A ⧸ q.asIdeal),
    MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add] at eq
  norm_cast at eq
  rw [← hn,← hm,show n = m + 1 from by omega,Nat.cast_succ]

end Domain
open AlgebraicGeometry CategoryTheory Topology

/-- Adjacent points of an integral scheme locally of finite type over a field
have codimensions differing by exactly one. -/
theorem graded_of_finiteType {T : Scheme.{0}} [IsIntegral T] (v : T ⟶ Spec (.of k))
    [LocallyOfFiniteType v] : Graded T := by
  intro x y h
  obtain ⟨U,hU,hy,-⟩ := exists_isAffineOpen_mem_and_subset (U:=⊤) (x:=y) trivial
  have hx : x ∈ U := (show x ⤳ y from h.1.le).mem_open U.isOpen hy
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  let e := (Scheme.ΓSpecIso (.of k)).inv
  let a := e ≫ v.appLE ⊤ U (by simp)
  let : Algebra k Γ(T,U) := a.hom.toAlgebra
  have : Algebra.FiniteType k Γ(T,U) :=
    (v.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
      (RingHom.FiniteType.of_surjective e.hom (ConcreteCategory.bijective_of_isIso e).2)
  obtain ⟨p,rfl⟩ := (show x ∈ Set.range hU.fromSpec by rwa [hU.range_fromSpec])
  obtain ⟨q,rfl⟩ := (show y ∈ Set.range hU.fromSpec by rwa [hU.range_fromSpec])
  have lt {s t : Spec Γ(T,U)} : hU.fromSpec s < hU.fromSpec t ↔ s < t :=
    and_congr hU.fromSpec.isEmbedding.toIsInducing.specializes_iff
      (not_congr hU.fromSpec.isEmbedding.toIsInducing.specializes_iff)
  have h' : q ⋖ p := ⟨lt.mp h.1,fun _ i j => h.2 (lt.mpr i) (lt.mpr j)⟩
  have cov := ((apply_covBy_apply_iff (specOrderIsoPrimeSpectrum Γ(T,U))).mpr h').ofDual
  rw [coheight_eq_of_isOpenImmersion,coheight_eq_of_isOpenImmersion,
    ← idealHeight_eq_coheight,← idealHeight_eq_coheight]
  exact affine_jump k cov

#print axioms graded_of_finiteType

end H4.Generic.Cycles.Low
end
