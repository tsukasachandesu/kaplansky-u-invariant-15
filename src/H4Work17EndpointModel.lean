import H4Work17EndpointPlanes
import H4Work10CoordinatesSplit
import H4Work05Projective
import H4HironakaIAS

/-! # 座標に使う対角模型での普遍性、射影埋め込みと解消 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic.IncidenceChart H4.LM H4.Orthogonal H4.Orthogonal.BigCell
namespace H4.Work.T17
open T10.Family T05.Plucker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
variable {F : Type} [Field F] (f : K₀ →+* F)

abbrev groundProjection : model f ⟶ Gr.ground := pullback.snd _ _
abbrev toGrass : model f ⟶ Gr.scheme := groundProjection f ≫ Gr.groundPlane

theorem projection_over :
    (groundProjection f ≫ Gr.groundMap) = (proj f ≫ toBase f) := pullback.condition.symm

theorem model_iso_plane (y : model f) :
    inCoordinates (atResidue (proj f) y) (coeff f) (quotientAt (proj f) (groundProjection f) y) :=
  quotient_iso _ _ f (projection_over f) y

theorem diag_model {Z : Scheme.{0}} (x : Z ⟶ Spec (.of F)) :
    diagAt (coeff f) x = Gr.form (x ≫ toBase f) := by
  unfold diagAt Gr.form
  congr 1
  funext i
  exact (Segre.read_spec x f (coeff₀ i)).symm

theorem universal {Z : Scheme.{0}} (b : Z ⟶ Gr.ground) :
    Gr.orthogonal (Gr.form (b ≫ Gr.groundMap)) (b ≫ Gr.groundPlane) := by
  intro T y i u hu
  rw [← Gr.form_comp,← Category.assoc,Gr.form_comp (y ≫ b)]
  exact Gr.ground_valid (y ≫ b) i u (by rw [Category.assoc]; exact hu)

theorem classify (T : Scheme.{0}) (x : T ⟶ Spec (.of F)) (v : T ⟶ Gr.scheme) :
    Gr.orthogonal (diagAt (coeff f) x) v ↔
    ∃! u : T ⟶ model f, (u ≫ proj f) = x ∧ (u ≫ toGrass f) = v := by
  rw [diag_model,Gr.ground_points]
  constructor
  · rintro ⟨g,⟨h,hv⟩,uniq⟩
    refine ⟨pullback.lift x g h.symm,⟨pullback.lift_fst ..,?_⟩,?_⟩
    · rw [toGrass,groundProjection,← Category.assoc,pullback.lift_snd,hv]
    rintro b ⟨hb,he⟩
    apply pullback.hom_ext
    · rw [pullback.lift_fst]; exact hb
    · rw [pullback.lift_snd]
      apply uniq
      refine ⟨?_,by rw [Category.assoc]; exact he⟩
      rw [Category.assoc,← pullback.condition,← Category.assoc]
      exact congrArg (· ≫ toBase f) hb
  · rintro ⟨b,⟨hb,he⟩,_⟩
    apply (Gr.ground_points _ _).mp
    have h : ((b ≫ groundProjection f) ≫ Gr.groundMap) = (x ≫ toBase f) := by
      rw [Category.assoc,projection_over,← Category.assoc,hb]
    have w : ((b ≫ groundProjection f) ≫ Gr.groundPlane) = v := by
      rw [Category.assoc]; exact he
    rw [← h,← w]
    exact @universal T (b ≫ groundProjection f)

theorem model_qp : QuasiProjective (proj f) := by
  have := charZero_stage f
  apply quasi (coeff f) _ (toGrass f)
  refine ⟨?_, fun x v => classify f _ x v⟩
  rw [diag_model,← projection_over]
  exact @universal (model f) (groundProjection f)

def resolve : Resolution (proj f) := by
  have := charZero_stage f
  exact IAS.resolution _ (model_qp f)

#print axioms model_qp
#print axioms resolve
end H4.Work.T17
end
