import H4Comparison
import H4Affine
import H4IndexFlags
import H4ProjectiveOpen
import H4ProjectiveIndex
import H4Codimension
import H4FlagFormula
import CriticalLoss

/-! Conditional reduction of the original H4 to geometric realizations at
reachable fields. No choice of compatible split models across the entire
tower is required. Only the heights and the images must agree. -/
noncomputable section
namespace Kap15.H4Integration
open H4

/-- Use the actual field from Reached.extend on the affine open model. -/
def quadField16 {F : Type} [Field F] (b : Fin 16 → F) (hb : Aniso b)
    [hn : Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)] :
    letI : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m := 13) b + 0*t) := hn
    letI := H4Coordinates.affineIntegral (m := 13) b (anisotropic_coeff_ne_zero b hb)
    Quad b ≃+* (QuadricCycle.Chart.affine b (H4Coordinates.lastForm (m := 13))).functionField :=
  letI : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m := 13) b + 0*t) := hn
  H4Coordinates.quadricField (m := 13) b (anisotropic_coeff_ne_zero b hb)

/-- The precise 16-variable extension in Reached.extend, over its actual base F. -/
def projectiveQuadField16 {F : Type} [Field F] [NeZero (2 : F)]
    (b : Fin 16 → F) (hb : Aniso b) :
    letI := chart_field (m := 13) b (anisotropic_coeff_ne_zero b hb)
    letI := (H4Coordinates.projective_integral_open (m := 13) b
      (anisotropic_coeff_ne_zero b hb)).1
    letI := (H4Coordinates.projectiveBaseMap (m := 13) b
      (anisotropic_coeff_ne_zero b hb)).toAlgebra
    Quad b ≃ₐ[F] (QuadricCycle.Chart.projective b).functionField :=
  letI := chart_field (m := 13) b (anisotropic_coeff_ne_zero b hb)
  H4Coordinates.projectiveAlgEquiv (m := 13) b (anisotropic_coeff_ne_zero b hb)

/-- The embedding from the original generic field is unchanged under the comparison. -/
theorem projectiveQuadField16_comp {F : Type} [Field F] (f : K₀ →+* F)
    (b : Fin 16 → F) (hb : Aniso b) :
    letI := charZero_stage f
    letI := chart_field (m := 13) b (anisotropic_coeff_ne_zero b hb)
    letI := (H4Coordinates.projective_integral_open (m := 13) b
      (anisotropic_coeff_ne_zero b hb)).1
    letI := (H4Coordinates.projectiveBaseMap (m := 13) b
      (anisotropic_coeff_ne_zero b hb)).toAlgebra
    (projectiveQuadField16 b hb).toRingEquiv.toRingHom.comp ((algebraMap F (Quad b)).comp f) =
      (H4Coordinates.projectiveBaseMap (m := 13) b (anisotropic_coeff_ne_zero b hb)).comp f := by
  have := charZero_stage f
  have := chart_field (m := 13) b (anisotropic_coeff_ne_zero b hb)
  apply RingHom.ext
  intro x
  exact H4Coordinates.projectiveField_const (m := 13) b (anisotropic_coeff_ne_zero b hb) (f x)

/-- The two actual flags and their last comparison, without any Chow inputs. -/
theorem twoFlags16 {F : Type} [Field F] {f : K₀ →+* F} (hist : Reached F f)
    {b : Fin 16 → F} (hb : Aniso b) :
    letI := charZero_stage f
    letI : Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t) :=
      chart_field (m := 13) b (anisotropic_coeff_ne_zero b hb)
    ∃ (p : H4Index.Indices f b) (l : p.LastChart),
      p.K 0 = H4Index.height f ∧ p.K 1 = H4Index.height ((algebraMap F (Quad b)).comp f) ∧
      3 ≤ p.K 4 ∧ p.q 3 = 4 ∧ p.s 3 = 4 ∧
      ((p.s 4 = 4 ∧ ¬ l.Partner) ∨
       (p.s 4 = 3 ∧ l.Partner ∧ Nine.TenData l.nine l.ten ∧
         Nonempty (Nine.Auxiliary l.nine l.ten))) := by
  have := charZero_stage f
  have : Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t) :=
    chart_field (m := 13) b (anisotropic_coeff_ne_zero b hb)
  obtain ⟨p,⟨l⟩⟩ := H4Index.indicesWithLast hist hb
  have lower := flag_bound_of_reached hist p.kRun.path
  refine ⟨p,l,p.start hist,p.first hist hb,p.fourth.upper lower.ranks,p.qEnd,p.sThird,?_⟩
  rcases p.sLast with h | ⟨h,_⟩
  · exact .inl ⟨h, fun hp => by have := l.partner_iff.mp hp; omega⟩
  · have hp := l.partner_iff.mpr h
    exact .inr ⟨h,hp,l.tenData (by omega),l.auxiliary hp⟩

/-- Heights are determined by the Clifford algebra at every reachable field.
The two adjacent stages use the very first edge of the supplied flag. -/
structure Inputs where
  image : ∀ {F : Type} [Field F], (K₀ →+* F) → Set R
  seed : ∃ (s : Split) (A : Stage s), A.height = H4Index.height (RingHom.id K₀) ∧
    A.image = image (RingHom.id K₀) ∧ Nonempty A.Initial
  extend : ∀ {F : Type} [Field F] (f : K₀ →+* F) (hist : Reached F f), LargeIndex (coeff f) →
    ∀ b : Fin 16 → F, Aniso b → ∀ [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)],
      ∀ (p : H4Index.Indices f b) (l : p.LastChart), H4Brauer.Flags f b →
      ∃ (s : Split) (A B : Stage s), A.height = p.K 0 ∧ A.image = image f ∧
        B.height = p.K 1 ∧
        B.image = image ((algebraMap F (Quad b)).comp f) ∧ Nonempty (l.StepData hist A B)
  point : ∀ {F : Type} [Field F] (f : K₀ →+* F), Reached F f → MatrixCase (coeff f) →
    ∃ (s : Split) (A : Stage s), A.image = image f ∧ Nonempty (Incidence A (Diag (coeff f)))

namespace Inputs
variable (d : Inputs) {F : Type} [Field F] {f : K₀ →+* F}

theorem tower (r : Reached F f) :
    ∃ n, LocalTower (H4Index.height (RingHom.id K₀)) (d.image (RingHom.id K₀)) n
      (H4Index.height f) (d.image f) := by
  induction r with
  | base => exact ⟨0,.base⟩
  | @extend F inst f prior b hb hn ih =>
    obtain ⟨n,t⟩ := ih
    obtain ⟨p,⟨l⟩⟩ := H4Index.indicesWithLast prior hb
    obtain ⟨s,A,B,ha,ia,hb',ib,⟨e⟩⟩ :=
      d.extend f prior (index_tower prior) b hb p l (p.brauerFlags prior)
    have step := (e.extension ha hb').step
    rw [p.start prior] at ha
    rw [p.first prior hb] at hb'
    rw [← ha,← ia] at t
    refine ⟨n+1,?_⟩
    rw [← hb',← ib]
    exact .extend t step

include d in
theorem aniso (r : Reached F f) : Aniso (coeff f) := by
  rcases index_tower r with hd | hm
  · exact aniso_at_division f hd
  obtain ⟨n,t⟩ := d.tower r
  obtain ⟨s,A,ha,ia,⟨start⟩⟩ := d.seed
  have hi : A.I := by
    rw [Stage.I,ha]
    exact H4Index.initial _
  rw [← ha,← ia] at t
  have ht := (t.preserve hi (A.H_iff.mp (A.initial_H start))).2
  obtain ⟨s',B,ib,⟨inc⟩⟩ := d.point f r hm
  rw [← ib] at ht
  intro x hx
  apply inc.anisotropic (B.H_iff.mpr ht) x
  simpa only [Diag, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, _root_.sq] using hx

end Inputs
end Kap15.H4Integration

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2

/-- Conditional on the initial generic variety, the one-step geometry,
and the incidence construction in the matrix case. -/
theorem h4_of_integrated (d : Kap15.H4Integration.Inputs) : H4 := by
  apply h4_of_aniso
  intro F inst f r
  exact d.aniso r

#print axioms _root_.H4.Orthogonal.OG.extensionEquiv_le_iff
#print axioms Kap15.H4Integration.quadField16
#print axioms Kap15.H4Integration.projectiveQuadField16
#print axioms Kap15.H4Integration.projectiveQuadField16_comp
#print axioms Kap15.H4Integration.twoFlags16
#print axioms Kap15.H4Integration.Inputs.tower
#print axioms h4_of_integrated
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
end
