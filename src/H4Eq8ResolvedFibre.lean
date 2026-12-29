import H4EulerSpreadSource
import H4DeformInfinity
import H4DeformCentre

/-! # Scheme-theoretic inverse images of the fibres on the resolved pencil -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.Stacks433 H4.Generic
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z T P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

/-- The lift is a full inverse image as an ideal sheaf, not just a set of points. -/
theorem lift_in_open (u : Z ⟶ X) (U : X.Opens) [IsIso (u ∣_ U)]
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : ∀ y, i y ∈ U) :
    ∃ j : Y ⟶ Z, IsClosedImmersion j ∧ j ≫ₘ u = i ∧ j.ker = i.ker.comap u := by
  have := isIso_over_open u U i hi
  obtain ⟨j,h⟩ := EulerGeometry.Spread.lifted u i
  refine ⟨j,?_,h.w.trans (Category.id_comp _),?_⟩
  · rw [← h.isoPullback_hom_fst]; infer_instance
  rw [← h.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

theorem smooth_off_blowup (q : T ⟶ Spec (.of k)) [Smooth q]
    {K : T.IdealSheafData} (π : X ⟶ T) [IsProper π] (hb : IsBlowupAlongIdealSheaf π K)
    (x : X) (hx : π x ∉ K.support) : x ∈ (π ≫ₘ q).smoothLocus := by
  let U : T.Opens := K.support.compl
  have hr := hb.restrict U
  rw [comap_eq_top_of_notMem_support U.ι K (fun y => y.2)] at hr
  have := hr.isIso_of_top
  let W : X.Opens := π ⁻¹ᵁ U
  have sm : Smooth (W.ι ≫ₘ π ≫ₘ q) := by
    rw [← Category.assoc,← morphismRestrict_ι,Category.assoc]
    infer_instance
  have hm : W.ι ⁻¹ᵁ (π ≫ₘ q).smoothLocus = ⊤ := by
    rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
  exact (show (⟨x,hx⟩ : W) ∈ W.ι ⁻¹ᵁ (π ≫ₘ q).smoothLocus by rw [hm]; trivial)

/-- Unlike the zero fibre, the infinity fibre is entirely off the centre, so both
lifts and the ideal equality are unconditional for an arbitrary centre `J`. -/
theorem resolved_infinity [LocallyOfFiniteType p] (V : Source p) (J : V.Y.IdealSheafData) (π : X ⟶ total V)
    [IsProper π] (hb : IsBlowupAlongIdealSheaf π (centreIdeal V J)) (u : Z ⟶ X)
    [IsIso (u ∣_ ((π ≫ₘ (ambient V).f) ≫ₘ p).smoothLocus)] :
    ∃ j : V.Y ⟶ Z, IsClosedImmersion j ∧ j ≫ₘ u ≫ₘ π = infinitySection V ∧
      j.ker = (infinitySection V).ker.comap (u ≫ₘ π) := by
  let U : (total V).Opens := (centreIdeal V J).support.compl
  have hr := hb.restrict U
  rw [comap_eq_top_of_notMem_support U.ι (centreIdeal V J) (fun y => y.2)] at hr
  have := hr.isIso_of_top
  have : IsClosedImmersion (infinitySection V) := (infinityPrime V).c.closed
  have off (y : V.Y) : infinitySection V y ∈ U := fun bad =>
    Set.disjoint_left.mp (disjoint_fibres V) (centre_support_le V J bad) (Set.mem_range_self y)
  obtain ⟨i,hi,ei,ki⟩ := lift_in_open π U (infinitySection V) off
  let q := (π ≫ₘ (ambient V).f) ≫ₘ p
  have inside (y : V.Y) : i y ∈ q.smoothLocus := by
    have changeBase (r s : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation r]
        [LocallyOfFinitePresentation s] (e : r = s) : r.smoothLocus = s.smoothLocus := by
      subst s; rfl
    rw [changeBase q _ (Category.assoc π (ambient V).f p)]
    apply smooth_off_blowup ((ambient V).f ≫ₘ p) π hb
    rw [← Scheme.Hom.comp_apply,ei]; exact off y
  obtain ⟨j,hj,ej,kj⟩ := lift_in_open u q.smoothLocus i inside
  exact ⟨j,hj,by rw [← Category.assoc,ej,ei],by rw [kj,ki,Scheme.IdealSheafData.comap_comp]⟩

#print axioms lift_in_open
#print axioms smooth_off_blowup
#print axioms resolved_infinity
end H4.LM.Corrected.Pencil.Deformation
end
