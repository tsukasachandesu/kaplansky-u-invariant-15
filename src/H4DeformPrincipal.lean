import H4DeformBlowup
import ResolutionCharZero.Coordinates.ChartGermParams
import ResolutionCharZero.Principalization.Seq.ComponentsAlongSeq
import ResolutionCharZero.Principalization.Seq.MarkedSeqLevels

/-! # Specialization along the actual sequence of a characteristic-zero principalization -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.LM.Truncated H4.Stacks433 H4.Stacks433.A3
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

/-- With empty boundary, a smooth closed centre has the regular parameters required
by `snc_chain`. The same affine neighbourhood works for all the generators. -/
theorem snc_of_smooth [CharZero k] (q : X ⟶ Spec (.of k)) [Smooth q] (J : X.IdealSheafData)
    [Smooth (J.subschemeι ≫ₘ q)] : WeakFactorisation.IsSNCCentre ⊤ J := by
  intro x hx
  classical
  obtain ⟨U,m,c,S,hxU,hU,hJ⟩ := exists_chart_restrictIdeal_eq_coordIdeal q J x hx
  have he := c.ideal_eq_span_coord hU J S hJ
  have hm : ∀ j ∈ S, X.presheaf.germ U x hxU (c.coord j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    intro j hj
    apply IsLocalRing.le_maximalIdeal ((mem_support_iff_stalkIdeal_ne_top J x).mp hx)
    apply germ_mem_stalkIdeal J x ⟨U,hU⟩ hxU
    rw [he]
    exact Ideal.subset_span ⟨j,hj,rfl⟩
  obtain ⟨n,f,hf,hreg⟩ := exists_sections_isRegularSystemOfParameters_containing_coords_germ
    hU c x hxU S hm
  let T := Finset.univ.filter fun i => f i ∈ c.coord '' (S : Set (Fin m))
  refine ⟨isRegularLocalRing_stalk_of_smooth q x, ⟨U,hU⟩, hxU, n, f, ∅, T, hreg, by simp, ?_⟩
  rw [he]
  apply congrArg Ideal.span
  ext a
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi⟩ := hf j hj
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj,hi.symm⟩, hi⟩
  · rintro ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2

variable (V : Source p) {I : V.Y.IdealSheafData} {E : List V.Y.IdealSheafData}
    (s : MarkedSeq (V.f ≫ₘ p) I E) (hn : NonzeroOnComponents I)

include hn in
theorem level_nonzero (i : ℕ) (hi : i ≤ s.length) : NonzeroOnComponents (s.ideal i) := by
  induction i with
  | zero =>
    rw [s.ideal_zero, BlowupSeq.structMap_zero]
    exact nonzeroOnComponents_comap_of_iso _ _ hn
  | succ i ih =>
    apply nonzeroOnComponents_of_controlledTransform effectiveCartierNoComponent
      _ _ (s.isBlowup_blowupMap i hi) 1 _ _ _ (ih (Nat.le_of_succ_le hi))
    rw [pow_one]
    exact s.ideal_succ i hi

include hn in
theorem level_geometry (i : ℕ) (hi : i ≤ s.length) :
    IsIntegral (s.obj i) ∧ IsProper (s.structMap i) ∧
    QuasiProjective (s.structMap i ≫ₘ V.f ≫ₘ p) := by
  have := isNoetherian_of_locallyOfFiniteType (V.f ≫ₘ p)
  induction i with
  | zero =>
    rw [BlowupSeq.structMap_zero]
    obtain ⟨n,j,hj,e⟩ := V.qp
    exact ⟨IsIntegral.of_isIso s.isoZero.inv, inferInstance,
      n, s.isoZero.hom ≫ₘ j, inferInstance, by rw [Category.assoc,e]⟩
  | succ i ih =>
    have h := Nat.le_of_succ_le hi
    obtain ⟨hint,hpr,hqp⟩ := ih h
    have := isNoetherian_blowupSeq_obj s.toBlowupSeq i h
    have hb := s.isBlowup_blowupMap i hi
    have small : ((s.center i).support : Set (s.obj i)) ≠ Set.univ := by
      intro he
      apply level_nonzero V s hn i h Set.univ
        (by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
      rw [← he]
      exact Scheme.IdealSheafData.support_antitone (s.ideal_vanishes i hi)
    have := isProper_of_isBlowupAlongIdealSheaf hb
    rw [BlowupSeq.structMap_succ, Category.assoc]
    exact ⟨(isIntegral_and_exists_dense_isIso_restrict _ _ _ _ hb small).1,
      inferInstance, blowupPreservesQP k _ _ _ hb hqp⟩

/-- Keep the actual scheme and structural morphism of each level over `P`. -/
def level (i : ℕ) (hi : i ≤ s.length) : Source p := by
  have h := level_geometry V s hn i hi
  have := h.1
  have := h.2.1
  exact {
    Y := s.obj i
    f := s.structMap i ≫ₘ V.f
    smooth := by rw [Category.assoc]; exact s.smooth_structMapOver i hi
    compact := by rw [Category.assoc]; infer_instance
    qp := by rw [Category.assoc]; exact h.2.2 }

variable [CharZero k]

/-- Every prefix preserves the decorated class modulo projective exceptional terms. -/
theorem level_chain (i : ℕ) (hi : i ≤ s.length) (ls : List (Line V.Y)) :
    Chain {w | B.ParityPencil.Projective w}
      ⟨level V s hn i hi, ls.map (Line.pull (s.structMap i))⟩ ⟨V, ls⟩ := by
  induction i with
  | zero =>
    have : IsIso (s.structMap 0) := by rw [BlowupSeq.structMap_zero]; infer_instance
    refine .rel _ _ (.iso ⟨asIso (s.structMap 0), rfl, ?_⟩)
    let : Std.Refl (@Line.Equiv (s.obj 0)) := ⟨Line.Equiv.refl⟩
    exact List.forall₂_refl _
  | succ i ih =>
    have h := Nat.le_of_succ_le hi
    have sm : Smooth (s.structMap i ≫ₘ V.f ≫ₘ p) := s.smooth_structMapOver i h
    have := s.center_smooth i hi
    have hc := snc_of_smooth (s.structMap i ≫ₘ V.f ≫ₘ p) (s.center i)
    have hg : s.blowupMap i ≫ₘ (level V s hn i h).f = (level V s hn (i+1) hi).f := by
      change s.blowupMap i ≫ₘ s.structMap i ≫ₘ V.f = s.structMap (i+1) ≫ₘ V.f
      rw [BlowupSeq.structMap_succ, Category.assoc]
    have step := snc_chain (U := level V s hn (i+1) hi) (V := level V s hn i h)
      (s.blowupMap i) hg (s.isBlowup_blowupMap i hi) hc (ls.map (Line.pull (s.structMap i)))
    have eq : (ls.map (Line.pull (s.structMap i))).map (Line.pull (s.blowupMap i)) =
        ls.map (Line.pull (s.structMap (i+1))) := by
      rw [List.map_map, BlowupSeq.structMap_succ]
      exact List.map_congr_left fun l _ => (Line.pull_comp _ _ l).symm
    rw [eq] at step
    exact .trans _ _ _ step (ih h)

#check @level_chain
#print axioms snc_of_smooth
#print axioms level_chain

end H4.LM.Corrected.Pencil.Deformation
end
