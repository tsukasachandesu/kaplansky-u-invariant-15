import H4Eq8Row
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-! # A degree-labelled tower of simple adjunctions

The ground field and its algebra maps are retained even through changes of
presentation. A transcendental step has label zero and needs no separate
infinite-rank convention in the induction.
-/
open IntermediateField Polynomial
namespace H4.LM.Corrected.Pencil.Equation
set_option autoImplicit false
set_option relaxedAutoImplicit false
variable {K E L : Type} [Field K] [Field E] [Field L] [Algebra K L]

inductive Tower (K : Type) [Field K] : (E : Type) → [Field E] → [Algebra K E] → ℕ → Prop
  | base : Tower K K 1
  | equiv {E L : Type} [Field E] [Field L] [Algebra K E] [Algebra K L] {n : ℕ}
      (e : E ≃ₐ[K] L) (h : Tower K E n) : Tower K L n
  | simple {E L : Type} [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
      [IsScalarTower K E L] {n : ℕ} (a : L) (ha : a ≠ 0) (h : Tower K E n) :
      Tower K E⟮a⟯ (n * (minpoly E a).natDegree)

theorem simple_degree (K : Type) [Field K] [Algebra K L] (a : L) :
    Module.finrank K K⟮a⟯ = (minpoly K a).natDegree := by
  by_cases h : IsIntegral K a
  · exact adjoin.finrank h
  rw [minpoly.eq_zero h, natDegree_zero]
  apply Module.finrank_of_infinite_dimensional
  intro hf
  exact h ((IsIntegral.of_finite K (AdjoinSimple.gen K a)).map K⟮a⟯.val)

theorem tower_degree {n : ℕ} (h : Tower K L n) : Module.finrank K L = n := by
  induction h with
  | base => exact Module.finrank_self K
  | equiv e h ih => exact e.toLinearEquiv.finrank_eq.symm.trans ih
  | simple a ha h ih => rw [← ih, ← simple_degree, Module.finrank_mul_finrank]

/-- No finite-dimensionality, primitive element, or transcendence basis is needed. -/
theorem tower (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.EssFiniteType K L] :
    Tower K L (Module.finrank K L) := by
  classical
  obtain ⟨s,hs⟩ := fg_top K L
  have step (t : Finset L) : ∃ n, Tower K (adjoin K (t : Set L)) n := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, adjoin_empty]
      exact ⟨1,.equiv (botEquiv K L).symm .base⟩
    | @insert a t _ ih =>
      obtain ⟨n,hn⟩ := ih
      rw [Finset.coe_insert]
      by_cases ha : a ∈ adjoin K (t : Set L)
      · have eq : adjoin K (insert a (t : Set L)) = adjoin K (t : Set L) := by
          refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin.mono K _ _ (Set.subset_insert _ _))
          exact Set.insert_subset ha (subset_adjoin K _)
        rw [eq]
        exact ⟨n,hn⟩
      · have ne : a ≠ 0 := fun e => ha (e.symm ▸ zero_mem _)
        rw [← Set.union_singleton, ← adjoin_adjoin_left]
        exact ⟨_,.simple a ne hn⟩
  have v := step s
  rw [hs] at v
  obtain ⟨n,hn⟩ := v
  have h : Tower K L n := .equiv topEquiv hn
  rw [tower_degree h]
  exact h

variable {A : Type} [CommRing A] [Algebra A K] [IsFractionRing A K] {a : L}

/-- Test the image of a field map on the affine coefficients and the one ratio. -/
theorem generator_surjective (g : E →+* K⟮a⟯)
    (base : ∀ r : A, algebraMap K K⟮a⟯ (algebraMap A K r) ∈ g.fieldRange)
    (gen : AdjoinSimple.gen K a ∈ g.fieldRange) : Function.Surjective g := by
  let f := K⟮a⟯.val.toRingHom.comp g
  have base' (x : K) : algebraMap K L x ∈ f.fieldRange := by
    obtain ⟨r,s,_,rfl⟩ := IsFractionRing.div_surjective A x
    rw [map_div₀]
    apply f.fieldRange.div_mem
    · obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp (base r)
      exact ⟨x,congrArg Subtype.val hx⟩
    · obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp (base s)
      exact ⟨x,congrArg Subtype.val hx⟩
  have mem (x : L) (hx : x ∈ adjoin K {a}) : x ∈ f.fieldRange := by
    induction hx using IntermediateField.adjoin_induction K with
    | mem y hy =>
      obtain rfl : y = a := hy
      obtain ⟨t,ht⟩ := RingHom.mem_fieldRange.mp gen
      exact ⟨t,congrArg Subtype.val ht⟩
    | algebraMap r => exact base' r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
    | inv x _ hx => exact inv_mem hx
  intro x
  obtain ⟨y,hy⟩ := RingHom.mem_fieldRange.mp (mem x x.property)
  exact ⟨y,Subtype.ext hy⟩

theorem independent [IsDomain A] (ha : Transcendental K a) :
    Function.Injective (eval₂RingHom ((algebraMap K K⟮a⟯).comp (algebraMap A K))
      (AdjoinSimple.gen K a)) := by
  intro p q hp
  apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
  apply (transcendental_iff_injective.mp ha)
  change aeval (K⟮a⟯.val (AdjoinSimple.gen K a)) _ = aeval (K⟮a⟯.val (AdjoinSimple.gen K a)) _
  rw [aeval_algHom_apply, aeval_algHom_apply, aeval_def, aeval_def, eval₂_map, eval₂_map]
  exact congrArg K⟮a⟯.val hp

/-- Equations in the actual simple extension, using the coefficients computed
in the ambient field and any nonzero pivot. -/
theorem adjoin_charts [IsDomain A] (hi : IsIntegral K a) (ha : a ≠ 0)
    (u : Fin ((minpoly K a).natDegree+1) → A) (j : Fin ((minpoly K a).natDegree+1))
    (hj : (minpoly K a).coeff j ≠ 0)
    (h : ∀ i, algebraMap A K (u i) = (minpoly K a).coeff i / (minpoly K a).coeff j) :
    let f := (algebraMap K K⟮a⟯).comp (algebraMap A K)
    let m := minpoly K a
    let F := row u
    let b := AdjoinSimple.gen K a
    F.natDegree = Module.finrank K K⟮a⟯ ∧ F.coeff 0 ≠ 0 ∧ Defines f b F ∧
      Defines f b⁻¹ (reflect m.natDegree F) ∧
      F.map (algebraMap A K) = C (algebraMap A K (F.coeff 0)) * (C (m.coeff 0)⁻¹ * m) := by
  have hb : IsIntegral K (AdjoinSimple.gen K a) :=
    (isIntegral_algHom_iff K⟮a⟯.val Subtype.val_injective).mp hi
  have hn : AdjoinSimple.gen K a ≠ 0 := fun he => ha (congrArg Subtype.val he)
  have e := normalized_charts (A := A) hb hn
  rw [minpoly_gen] at e
  dsimp only
  rw [simple_degree]
  refine e u j ?_ (c := ((minpoly K a).coeff j)⁻¹) ?_
  · apply IsFractionRing.injective A K
    rw [h,div_self hj,map_one]
  · intro l
    rw [h,div_eq_mul_inv,mul_comm]

#print axioms simple_degree
#print axioms tower_degree
#print axioms tower
#print axioms generator_surjective
#print axioms independent
#print axioms adjoin_charts
end H4.LM.Corrected.Pencil.Equation
