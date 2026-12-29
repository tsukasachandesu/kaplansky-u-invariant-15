import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Parity descent on a ratio chart, including its branch fibre -/
open Polynomial
namespace H4.LM.Corrected.Pencil.Parity
variable {R : Type} [CommRing R]

/-- Two-term version of the power-substitution basis (cf. TauCeti, ExpandBasis). -/
theorem decompose (p : R[X]) : ∃ a b : R[X], p = expand R 2 a + X * expand R 2 b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,b,rfl⟩ := hp
    obtain ⟨c,d,rfl⟩ := hq
    exact ⟨a+c,b+d,by rw [map_add,map_add,mul_add]; abel⟩
  | monomial n r =>
    rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact ⟨monomial k r,0,by rw [map_zero,mul_zero,add_zero,expand_monomial,mul_two]⟩
    · exact ⟨0,monomial k r,by rw [map_zero,zero_add,expand_monomial,mul_comm X,
        monomial_mul_X,mul_comm k]⟩

theorem sign_expand (p : R[X]) : aeval (-X : R[X]) (expand R 2 p) = expand R 2 p := by
  have e : (aeval (-X : R[X])).comp (expand R 2) = expand R 2 := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,expand_X,map_pow,aeval_X,neg_sq]
  exact DFunLike.congr_fun e p

variable (J : Ideal R[X]) (two : IsUnit (2 : R))
  (stable : ∀ p ∈ J, aeval (-X : R[X]) p ∈ J) (sat : ∀ p : R[X], X * p ∈ J → p ∈ J)
include two stable sat

theorem coefficients {a b : R[X]} (h : expand R 2 a + X * expand R 2 b ∈ J) :
    expand R 2 a ∈ J ∧ expand R 2 b ∈ J := by
  have e := stable _ h
  rw [map_add,sign_expand,map_mul,aeval_X,sign_expand,neg_mul] at e
  have hu : IsUnit (2 : R[X]) := by simpa only [map_ofNat] using two.map (C : R →+* R[X])
  have half (p : R[X]) (hp : 2*p ∈ J) : p ∈ J := by
    obtain ⟨u,eu⟩ := hu
    rw [← eu] at hp
    simpa using J.mul_mem_left (↑u⁻¹ : R[X]) hp
  constructor
  · apply half
    convert J.add_mem h e using 1
    ring
  · apply sat
    apply half
    convert J.sub_mem h e using 1
    ring

/-- Scheme-theoretic inverse image, without reducing the branch fibre. -/
theorem pullback_ideal : Ideal.map (expand R 2) (Ideal.comap (expand R 2) J) = J := by
  refine le_antisymm Ideal.map_comap_le ?_
  intro p hp
  obtain ⟨a,b,rfl⟩ := decompose p
  obtain ⟨ha,hb⟩ := coefficients J two stable sat hp
  exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ (Ideal.mem_comap.mpr ha))
    (Ideal.mul_mem_left _ X (Ideal.mem_map_of_mem _ (Ideal.mem_comap.mpr hb)))

noncomputable abbrev downIdeal := Ideal.comap (expand R 2) J

noncomputable def squareMap : (R[X] ⧸ downIdeal J) →+* (R[X] ⧸ J) :=
  Ideal.quotientMap J (expand R 2).toRingHom le_rfl

theorem rank_two :
    letI := (squareMap J).toAlgebra
    Nonempty (Module.Basis (Fin 2) (R[X] ⧸ downIdeal J) (R[X] ⧸ J)) := by
  let := (squareMap J).toAlgebra
  let v : Fin 2 → R[X] ⧸ J := ![1,Ideal.Quotient.mk J X]
  have eq (a b : R[X]) : Ideal.Quotient.mk (downIdeal J) a • v 0 +
      Ideal.Quotient.mk (downIdeal J) b • v 1 =
      Ideal.Quotient.mk J (expand R 2 a + X * expand R 2 b) := by
    change squareMap J _ * 1 + squareMap J _ * Ideal.Quotient.mk J X = _
    rw [mul_one,mul_comm _ (Ideal.Quotient.mk J X),
      map_add,map_mul]
    rfl
  refine ⟨Module.Basis.mk (v := v) ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro f hf
    rw [Fin.sum_univ_two] at hf
    rw [Fin.forall_fin_two]
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (f 0)
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (f 1)
    rw [← ha,← hb,eq,Ideal.Quotient.eq_zero_iff_mem] at hf
    rw [← ha,← hb,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem]
    exact coefficients J two stable sat hf
  · intro p _
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨a,b,rfl⟩ := decompose q
    rw [← eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))

theorem finite_flat : (squareMap J).Finite ∧ (squareMap J).Flat := by
  let := (squareMap J).toAlgebra
  obtain ⟨b⟩ := rank_two J two stable sat
  have := Module.Free.of_basis b
  exact ⟨Module.Finite.of_basis b,Module.Flat.of_free⟩

omit sat in
/-- In a nonempty integral chart the ratio need not be a unit. -/
theorem integral_chart [hp : J.IsPrime] (hx : X ∉ J) :
    Ideal.map (expand R 2) (downIdeal J) = J ∧ (squareMap J).Finite ∧ (squareMap J).Flat ∧
    (letI := (squareMap J).toAlgebra
     Module.finrank (R[X] ⧸ downIdeal J) (R[X] ⧸ J) = 2) := by
  have reg (p : R[X]) (h : X * p ∈ J) := (hp.mem_or_mem h).resolve_left hx
  obtain ⟨hf,hl⟩ := finite_flat J two stable reg
  refine ⟨pullback_ideal J two stable reg,hf,hl,?_⟩
  let := (squareMap J).toAlgebra
  have : (downIdeal J).IsPrime := Ideal.comap_isPrime _ J
  obtain ⟨b⟩ := rank_two J two stable reg
  exact (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)

#print axioms pullback_ideal
#print axioms rank_two
#print axioms integral_chart
end H4.LM.Corrected.Pencil.Parity
