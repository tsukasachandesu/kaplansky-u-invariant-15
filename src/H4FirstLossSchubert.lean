import H4SchubertModel
import H4LossVector
import H4OppositeFlag

/-! Specialize to the vector and field of Reached.extend, using the actual
generic fibre of Geometry. The chart builder takes an aligned frame. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Orthogonal H4.Orthogonal.BigCell H4.Orthogonal.BigCell.Schubert
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
namespace Kap15.LowFlag
open QuadricCycle.Chart H4Coordinates _root_.Kaplansky
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] (f : K₀ →+* F) {b : Fin 16 → F} (hb : Aniso b)
    [hn : Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t)] [IsIntegral (projective b)]
    (z : Fin 15 → Quad b)

attribute [local instance] chart16

/-- The row representative is fixed by the chart itself, before choosing a basis. -/
theorem represents_incidence {K : Type} [Field K] (u : K) (hu : u ^ 2 = -1)
    {W : Scheme.{0}} {j : H4.Orthogonal.BigCell.affine 5 K ⟶ W} (π : W ⟶ Spec (.of K))
    (d : Realization j 15) : Represents d row (j (incidencePt 5 K)) := by
  intro w
  let A := Schubert.flag (d.frame w) (atResidue π w u)
    (by rw [← map_pow,hu,map_neg,map_one])
  exact ⟨A,(d.incidence w).trans (single_iff A row ((single_iff_row _).mpr rfl) _).symm⟩

/-- No splitting data are assumed for this step. -/
theorem loss_frame (hne : z ≠ 0)
    (hz : (∑ j, algebraMap F (Quad b) (coeff f j) * z j ^ 2) = 0) :
    ∃ L : IntermediateField (projective b).functionField (AlgebraicClosure (projective b).functionField),
      FiniteDimensional (projective b).functionField L ∧ ∃ u : L, u ^ 2 = -1 ∧
      ∃ e : Frame (Diag (algebraMap (projective b).functionField L ∘ lossCoeffs f hb)) 5,
        direction e = algebraMap (projective b).functionField L ∘ lossVector hb z := by
  let ρ := projectiveBaseMap (m:=13) b (anisotropic_coeff_ne_zero b hb)
  have : CharZero (projective b).functionField := charZero_stage (ρ.comp f)
  have h (j) : lossCoeffs f hb j ≠ 0 := fun hj =>
    coeff_ne f j (ρ.injective (hj.trans (map_zero ρ).symm))
  obtain ⟨L,hL,u,hu,frame⟩ := finite_aim _ _ h (lossVector_ne hb z hne) (lossVector_zero f hb z hz)
  exact ⟨L,hL,u,hu,frame (RingHom.id L)⟩

/-- Actual field-valued planes, without any scheme, Chow or basis hypotheses. -/
theorem loss_incidence (hne : z ≠ 0)
    (hz : (∑ j, algebraMap F (Quad b) (coeff f j) * z j ^ 2) = 0) :
    ∃ L : IntermediateField (projective b).functionField (AlgebraicClosure (projective b).functionField),
      FiniteDimensional (projective b).functionField L ∧
      ∃ (e : Frame (Diag (algebraMap (projective b).functionField L ∘ lossCoeffs f hb)) 5)
        (A : Levels e), (∀ d ≤ 15, Module.finrank L (A.step d) = d) ∧
        (∀ U, Meets A row U ↔ (algebraMap (projective b).functionField L ∘ lossVector hb z) ∈ U.U) ∧
        ∀ p U, (Meets A p U ∧ 5 ≤ Module.finrank L (U.U ⊓ e.base.U : Submodule L _)) ↔
          p = row ∧ U = e.plane 0 0 := by
  obtain ⟨L,hL,u,hu,e,axis⟩ := loss_frame f hb z hne hz
  let i := algebraMap (projective b).functionField L
  let ρ := projectiveBaseMap (m:=13) b (anisotropic_coeff_ne_zero b hb)
  have : CharZero L := charZero_stage (i.comp (ρ.comp f))
  have h (j) : (i ∘ lossCoeffs f hb) j ≠ 0 := fun hj =>
    coeff_ne f j ((i.comp ρ).injective (hj.trans (map_zero (i.comp ρ)).symm))
  let A := Schubert.flag e u hu
  refine ⟨L,hL,e,A,flag_rank e u hu (QuadraticMap.nondegenerate_polar_iff.mpr
    (diagonal_nondegenerate _ h)),?_,meet_opposite_iff e A⟩
  intro U
  rw [single_iff A row ((single_iff_row _).mpr rfl),line_iff,axis]

namespace Geometry
variable {f hb} {E D : Type} {p : H4Index.Indices f b}
    {base : E → Coeff} {next : D → Coeff} (g : Geometry p hb base next)

/-- Supplies exactly the last Nonempty witness in AnisoInputs.extend. The
ordinary split chart, basis, and the presentation of
the corrected theory are the remaining inputs. -/
theorem schubert_endpoint [GeometricallyIntegral g.onGeneric]
    (P : ∀ y, QuotientAt g.onGeneric 5 15 y)
    (iso : ∀ y, inCoordinates (atResidue g.onGeneric y) (lossCoeffs f hb) (P y))
    (build : ∀ (L : IntermediateField (projective b).functionField (AlgebraicClosure (projective b).functionField))
      [FiniteDimensional (projective b).functionField L] (u : L), u ^ 2 = -1 → ∀
      (e : Frame (Diag (algebraMap (projective b).functionField L ∘ lossCoeffs f hb)) 5)
      (axis : direction e = algebraMap (projective b).functionField L ∘ lossVector hb z),
      letI := charZero_stage ((projectiveBaseMap (m:=13) b (anisotropic_coeff_ne_zero b hb)).comp f)
      let i := Spec.map (CommRingCat.ofHom (algebraMap (projective b).functionField L))
      let pb := IsPullback.of_hasPullback g.onGeneric i
      ∃ (c : Reduction.ChartData pb P iso e) (B : SplitBasis c.realization),
        Nonempty (g.generic.InTruncation (c.geometry axis B)))
    (hne : z ≠ 0)
    (hz : (∑ j, algebraMap F (Quad b) (coeff f j) * z j ^ 2) = 0) :
    Nonempty g.generic.Endpoint := by
  obtain ⟨L,hL,u,hu,e,axis⟩ := loss_frame f hb z hne hz
  have := charZero_stage ((projectiveBaseMap (m:=13) b (anisotropic_coeff_ne_zero b hb)).comp f)
  obtain ⟨c,B,⟨cmp⟩⟩ := build L u hu e axis
  exact ⟨g.generic.endpointOfSchubert (c.geometry axis B) cmp⟩

end Geometry
#print axioms loss_frame
#print axioms loss_incidence
#print axioms represents_incidence
#print axioms Geometry.schubert_endpoint
end Kap15.LowFlag
end
