import H4Eq8Self
import H4Eq8EmbeddedTower
import H4DeformMultiplicity
import Desingularization.HironakaResolution.Blowup.BlowupExistence

/-! # Equivariant strong resolution over a relative base

The initial blowup may be singular. All its resolution centres avoid the generic
point of the corresponding level, and the top is an actual relative `Source`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.Stacks433
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {X Y P : Scheme.{0}}

/-- Lift the original scaling to the blowup of an invariant ideal, with no regularity
assumption on the centre or on the blowup. -/
theorem invariant_blowup {π : Y ⟶ X} {J : X.IdealSheafData}
    (hb : IsBlowupAlongIdealSheaf π J) (σ : X ⟶ X) [IsIso σ] (h : J.comap σ = J) :
    ∃ f : Y ⟶ Y, IsIso f ∧ f ≫ₘ π = π ≫ₘ σ ∧ (J.comap π).comap f = J.comap π := by
  have hinv : J.comap (inv σ) = J := by
    calc
      _ = (J.comap σ).comap (inv σ) := by rw [h]
      _ = J := by rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, J.comap_id]
  have h' : IsBlowupAlongIdealSheaf (π ≫ₘ σ) J := by
    have ht := hb.comp_iso_hom (asIso σ)
    change IsBlowupAlongIdealSheaf (π ≫ₘ σ) (J.comap (inv σ)) at ht
    rwa [hinv] at ht
  obtain ⟨e, he⟩ := h'.exists_iso hb
  refine ⟨e.hom, inferInstance, he, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, he, Scheme.IdealSheafData.comap_comp, h]

variable {k : Type} [Field k] [CharZero k] [IsIntegral X]
    (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (R : ResolutionRule.{0}) (hR : IsResolutionRule R)

include hR in
/-- A point over the original generic point survives on every level. -/
theorem resolution_levels (i : ℕ) (hi : i ≤ (R k X q).length) :
    let b := R k X q
    IsIntegral (b.obj i) ∧ ∃ y : b.obj i, b.structMap i y = genericPoint X ∧
      (i < b.length → y ∉ (b.center i).support) := by
  intro b
  obtain ⟨_, _, hu, _, hc, _⟩ := hR k X q
  have η := q.genericPoint_mem_smoothLocus_of_perfectField
  obtain ⟨z, hz⟩ := (iso_preimage b.topMap q.smoothLocus _ η).exists
  have pts (j : ℕ) (hj : j ≤ b.length) : ∃ y : b.obj j, b.structMap j y = genericPoint X ∧
      (j < b.length → y ∉ (b.center j).support) := by
    have eq : b.structMap j (b.down hj z) = genericPoint X := by
      rw [← Scheme.Hom.comp_apply, b.structMap_down hj]; exact hz
    refine ⟨b.down hj z, eq, ?_⟩
    intro lt bad
    have no : b.structMap j (b.down hj z) ∉ q.smoothLocus := hc j lt _ bad
    exact no (eq.symm ▸ η)
  refine ⟨?_, pts i hi⟩
  have := isNoetherian_of_locallyOfFiniteType q
  induction i with
  | zero => exact IsIntegral.of_isIso b.isoZero.inv
  | succ i ih =>
    have lt : i < b.length := hi
    have := ih lt.le
    have := isNoetherian_blowupSeq_obj b i lt.le
    obtain ⟨y, _, hy⟩ := pts i lt.le
    have small : ((b.center i).support : Set (b.obj i)) ≠ Set.univ := by
      intro eq
      apply hy lt
      change y ∈ ((b.center i).support : Set (b.obj i))
      rw [eq]; trivial
    exact (isIntegral_and_exists_dense_isIso_restrict _ _ _ _ (b.isBlowup_blowupMap i lt) small).1

include hR in
/-- The actual generic point is outside the centre, not merely outside a chosen chart. -/
theorem resolution_avoids (i : ℕ) (hi : i < (R k X q).length) :
    let b := R k X q
    letI := (resolution_levels q R hR i hi.le).1
    genericPoint (b.obj i) ∉ (b.center i).support := by
  intro b
  obtain ⟨hint, y, _, hy⟩ := resolution_levels q R hR i hi.le
  intro h
  exact hy hi ((genericPoint_specializes y).mem_closed (b.center i).support.isClosed h)

variable (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (r : X ⟶ P) [IsProper r]

/-- Return the smooth top, still isomorphic over the smooth locus, with an action over `P`
and invariance of every pulled-back invariant ideal. Only properness over `P` is needed. -/
theorem resolution_source (σ : X ⟶ X) [IsIso σ] (hs : σ ≫ₘ r = r)
    (hqp : QuasiProjective (r ≫ₘ p)) :
    ∃ (W : Source p) (u : W.Y ⟶ X) (f : W.Y ⟶ W.Y), u ≫ₘ r = W.f ∧ IsProper u ∧
      IsIso (u ∣_ (r ≫ₘ p).smoothLocus) ∧ IsIso f ∧ f ≫ₘ u = u ≫ₘ σ ∧ f ≫ₘ W.f = W.f ∧
      (∀ I : X.IdealSheafData, I.comap σ = I → (I.comap u).comap f = I.comap u) ∧
      (Diagonal.Embedded 2 (r ≫ₘ p) σ → Diagonal.Embedded 2 (W.f ≫ₘ p) f) := by
  obtain ⟨A, hA, lift⟩ := resolution_towerLift (r ≫ₘ p)
  let b := A k X (r ≫ₘ p)
  obtain ⟨l⟩ := lift σ (by rw [← Category.assoc, hs])
  obtain ⟨sm, pr, iso, _⟩ := hA k X (r ≫ₘ p)
  have : IsIntegral b.top := (resolution_levels (r ≫ₘ p) A hA b.length le_rfl).1
  let W : Source p := {
    Y := b.top, f := b.topMap ≫ₘ r
    smooth := by rw [Category.assoc]; exact sm
    qp := by rw [Category.assoc]; exact quasiProjectiveTop (blowupPreservesQP k) _ hqp b }
  let f := l.map b.length le_rfl
  have eq : f ≫ₘ b.topMap = b.topMap ≫ₘ σ := (l.square b.length le_rfl).w
  refine ⟨W, b.topMap, f, rfl, pr, iso, l.iso b.length le_rfl, eq, ?_, ?_, ?_⟩
  · change f ≫ₘ b.topMap ≫ₘ r = b.topMap ≫ₘ r
    rw [← Category.assoc, eq, Category.assoc, hs]
  · intro I hi
    rw [← Scheme.IdealSheafData.comap_comp, eq, Scheme.IdealSheafData.comap_comp, hi]
  · intro h
    change Diagonal.Embedded 2 ((b.topMap ≫ₘ r) ≫ₘ p) f
    rw [Category.assoc]
    exact h.levels (by norm_num) Parity.powers_two (by rw [← Category.assoc, hs]) l
      (fun i hi => (resolution_levels (r ≫ₘ p) A hA i hi).1)
      (resolution_avoids (r ≫ₘ p) A hA) b.length le_rfl

#print axioms invariant_blowup
#print axioms resolution_levels
#print axioms resolution_avoids
#print axioms resolution_source

end H4.LM.Corrected.Pencil.Deformation
end
