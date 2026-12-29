import H4FirstLossTower
import H4SchubertEndpoint

/-! The actual vector of the first loss, in the function field used by
Geometry.generic. Its coefficients use the generic point structure map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Kap15.LowFlag
open H4.Generic H4.Orthogonal H4.Orthogonal.BigCell H4Coordinates QuadricCycle.Chart
open _root_.Kaplansky
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] (f : K₀ →+* F) {b : Fin 16 → F} (hb : Aniso b)
  [hn : Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t)] [IsIntegral (projective b)]

attribute [local instance] chart16

def lossVector (z : Fin 15 → Quad b) : Vec (projective b).functionField 15 :=
  projectiveField (m:=13) b (anisotropic_coeff_ne_zero b hb) ∘ z

def lossCoeffs : Fin 15 → (projective b).functionField :=
  projectiveBaseMap (m:=13) b (anisotropic_coeff_ne_zero b hb) ∘ coeff f

variable (z : Fin 15 → Quad b) (hne : z ≠ 0)
    (hz : (∑ i, algebraMap F (Quad b) (coeff f i) * z i ^ 2) = 0)

include hne in
theorem lossVector_ne : lossVector hb z ≠ 0 := by
  intro h
  apply hne
  funext i
  apply (projectiveField (m:=13) b (anisotropic_coeff_ne_zero b hb)).injective
  rw [Pi.zero_apply,map_zero]
  exact congrFun h i

include hz in
theorem lossVector_zero : Diag (lossCoeffs f hb) (lossVector hb z) = 0 := by
  have h := congrArg (projectiveField (m:=13) b (anisotropic_coeff_ne_zero b hb)) hz
  simp only [map_sum,map_mul,map_pow,map_zero] at h
  have e (i) : projectiveField (m:=13) b (anisotropic_coeff_ne_zero b hb)
      (algebraMap F (Quad b) (coeff f i)) = lossCoeffs f hb i :=
    projectiveField_const (m:=13) b (anisotropic_coeff_ne_zero b hb) (coeff f i)
  simp only [e] at h
  simpa only [Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul,lossVector,
    Function.comp_apply,_root_.sq] using h

def lossPoint (hne : z ≠ 0) (hz : (∑ i, algebraMap F (Quad b) (coeff f i) * z i ^ 2) = 0) :
    QuadricPoints (Diag (lossCoeffs f hb)) := by
  refine ⟨Projectivization.mk _ (lossVector hb z) (lossVector_ne hb z hne),?_⟩
  rw [Projectivization.submodule_mk]
  intro x hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [QuadraticMap.map_smul,lossVector_zero f hb z hz,smul_zero]

theorem lossPoint_incident (U : OGr (Diag (lossCoeffs f hb)) 6) :
    (lossPoint f hb z hne hz).val.submodule ≤ U.U ↔ lossVector hb z ∈ U.U := by
  unfold lossPoint
  rw [Projectivization.submodule_mk,Submodule.span_singleton_le_iff_mem]

namespace Geometry
variable {f hb} {E L : Type} {p : H4Index.Indices f b}
    {base : E → Coeff} {next : L → Coeff} (g : Geometry p hb base next)

abbrev onGeneric := pullback.fst (eta (projective b) ≫ₛ projectBase b) g.v

theorem no_loss (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
    (good : Good base)
    (build : ∀ x : QuadricPoints (Diag (lossCoeffs f hb)),
      x.val.submodule = Submodule.span _ {lossVector hb z} →
      ∃ G : Reduction.SplitGeometry g.onGeneric (lossVector hb z),
        Nonempty (g.generic.InTruncation G))
    (hne : z ≠ 0) (hz : (∑ i, algebraMap F (Quad b) (coeff f i) * z i ^ 2) = 0) : False := by
  have := charZero_stage f
  have := CorrectedChow.properQuadric b
  obtain ⟨G,⟨h⟩⟩ := build (lossPoint f hb z hne hz) (by
    unfold lossPoint
    rw [Projectivization.submodule_mk])
  exact no_point ((g.step res).good res (CorrectedChow.qp_quadric b) good)
    (g.generic.point_of_schubert G h)

end Geometry
#print axioms lossPoint_incident
#print axioms Geometry.no_loss
end Kap15.LowFlag
end
