import ResolutionCharZero.MainTheorem
import ResolutionCharZero.Principalization.MarkedOrderReduction.PullbackCompare
import ResolutionCharZero.Descent.StrictPullbackCriterion
import ResolutionCharZero.Descent.SeqCalculus

/-! # Automorphisms of the actual resolution and principalization towers

A self-comparison already witnesses nonempty centres on the left. In particular
there is no need for a second application of functoriality at the identity.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Hironaka
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {X : Scheme.{0}} {σ : X ⟶ X} {s : BlowupSeq X}

/-- The maps, including the intermediate levels where exceptional primes are born. -/
structure TowerLift (σ : X ⟶ X) (s : BlowupSeq X) where
  map : ∀ i, i ≤ s.length → (s.obj i ⟶ s.obj i)
  iso : ∀ i hi, IsIso (map i hi)
  square : ∀ i hi, IsPullback (map i hi) (s.structMap i) (s.structMap i) σ
  step : ∀ i (hi : i < s.length),
    IsPullback (map (i+1) hi) (s.blowupMap i) (s.blowupMap i) (map i hi.le)
  center : ∀ i (hi : i < s.length), (s.center i).comap (map i hi.le) = s.center i

/-- A strict comparison gives one compatible family, not just an isomorphism at the top. -/
theorem towerLift_of_strict [IsIso σ] (h : IsStrictPullbackSeq σ s s) :
    Nonempty (TowerLift σ s) := by
  obtain ⟨-, m, z, step, center⟩ := h
  have sq := isPullback_structMap_of_isPullback_blowupMap σ s s s.length m z step
  exact ⟨⟨m, fun i hi => (sq i hi).isIso_fst_of_isIso, sq, step, fun i hi => (center i hi).symm⟩⟩

/-- In a self-comparison the nonempty centres on the left are also those on the right. -/
theorem towerLift_of_self [IsIso σ] (h : IsPullbackSeq σ s s) :
    Nonempty (TowerLift σ s) := by
  obtain ⟨c⟩ := h.nonemptyPullbackComparison
  exact towerLift_of_strict (h.isStrictPullbackSeq_of_surjective c.center_ne_top)

variable {k : Type} [Field k] [CharZero k] (p : X ⟶ Spec (.of k))

/-- Choose one strong resolution rule for all automorphisms of the given variety. -/
theorem resolution_towerLift [LocallyOfFiniteType p] [QuasiCompact p] [IsReduced X] :
    ∃ R : ResolutionRule.{0}, IsResolutionRule R ∧
      ∀ (f : X ⟶ X) [IsIso f], f ≫ p = p → Nonempty (TowerLift f (R k X p)) := by
  obtain ⟨R, hR, hF, -⟩ := strongResolutionOfSingularitiesCharZeroRelDim_holds.{0}
  exact ⟨R, hR, fun f _ hf => towerLift_of_self (hF k X X p p f 0 hf)⟩

variable [Smooth p] [QuasiCompact p] (I : X.IdealSheafData) (hn : NonzeroOnComponents I)

/-- Use the very marked sequence whose final ideal is the unit ideal. -/
theorem principal_towerLift (f : X ⟶ X) [IsIso f] (hf : f ≫ p = p) (hI : I.comap f = I) :
    let t := kollarPrincipalization k X p I hn [] (isSNCPosition_nil p)
    t.finalIdeal = ⊤ ∧ Nonempty (TowerLift f t.toBlowupSeq) := by
  refine ⟨isPrincAlg_kollarPrincipalization.final_eq_top k X p I hn [] (isSNCPosition_nil p), ?_⟩
  have hn' : NonzeroOnComponents (I.comap f) := hI.symm ▸ hn
  have strict := isPrincAlg_kollarPrincipalization.smooth_pullback_strict k X p I hn []
    (isSNCPosition_nil p) X p f hf hn' (isSNCPosition_nil p)
  -- Transport the dependent sequence, including the nonzero proof, before using strictness.
  revert strict
  generalize I.comap f = J at hn' hI ⊢
  subst J
  exact towerLift_of_strict

omit [CharZero k] in
/-- The exceptional ideal is fixed scheme-theoretically, before splitting into components. -/
theorem TowerLift.exceptional {q : X ⟶ Spec (.of k)} {J : X.IdealSheafData}
    {E : List X.IdealSheafData} {t : MarkedSeq q J E} (l : TowerLift σ t.toBlowupSeq)
    (i : ℕ) (hi : i < t.length) : (t.exceptional i).comap (l.map (i+1) hi) = t.exceptional i := by
  rw [t.exceptional_eq, ← Scheme.IdealSheafData.comap_comp, (l.step i hi).w,
    Scheme.IdealSheafData.comap_comp, l.center i hi]

#print axioms towerLift_of_strict
#print axioms towerLift_of_self
#print axioms resolution_towerLift
#print axioms principal_towerLift
#print axioms TowerLift.exceptional

end H4.LM.Corrected.Pencil.Deformation
end
