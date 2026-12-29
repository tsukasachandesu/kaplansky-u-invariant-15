import H4EulerAxisMember
import H4Work09ModelIndex

/-! # 六平面の同じ六列を全等方枠と射影束の六点に使う
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.Work.T06
open H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Perp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open H4.Generic.IncidenceChart H4.Work.T17 H4.Work.T10.Family
open H4.Stacks433.Two.Ground H4.Stacks433.Homogeneous Kap15 Matrix
variable {F K : Type} [Field F] [Field K] {f : K₀ →+* F}

theorem model_rays (u : Spec (.of K) ⟶ model f) (b : F →+* K)
    (eq : (u ≫ H4.Work.T10.Family.proj f) = Gr.Curve.arrow b) :
    ∃ v : Fin 6 → Fin 15 → K, LinearIndependent K v ∧
      (∀ j l, (∑ i, b (Kap15.coeff f i) * v j i * v l i) = 0) ∧
      ∀ i, ∃ t : Spec (.of K) ⟶ (Two.Ground.bundle f).Y,
        (t ≫ (Two.Ground.bundle f).f) = u ∧
        Homogeneous.Same (row (PointCut.gamma K ∘ v i)) (Split.planeVector (t ≫ Split.project f)) := by
  let p := u ≫ groundProjection f
  have hp : (p ≫ Gr.groundMap) = Spec.map (CommRingCat.ofHom (b.comp f)) := by
    rw [show p = u ≫ groundProjection f from rfl,Category.assoc,projection_over,← Category.assoc,eq]
    exact (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom b)).symm
  obtain ⟨e,x,hx⟩ := on_chart (p ≫ Gr.groundPlane)
  let M := H4.Work.T17.columns e x
  have li : LinearIndependent K M.col := by
    have h := (Pi.basisFun K U).linearIndependent.map' M.mulVecLin
      (LinearMap.ker_eq_bot.mpr (col_injective e x))
    simpa only [Function.comp_def,Pi.basisFun_apply,mulVecLin_apply,mulVec_single_one] using h
  refine ⟨M.col,li,?_,?_⟩
  · have h := Gr.ground_valid p e x hx
    rw [← Gr.form_comp,hp] at h
    have a := congrArg (fun A : Matrix U U Γ(Spec (.of K), ⊤) => A.map (evalK K)) h
    rw [Matrix.map_mul,Matrix.map_mul,transpose_map,eval_form,Matrix.map_zero _ (map_zero _)] at a
    change Mᵀ * diagonal (Kap15.coeff (b.comp f)) * M = 0 at a
    intro j l
    have t := congrArg (fun A : Matrix U U K => A j l) a
    rw [Matrix.mul_apply] at t
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.zero_apply] at t
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) t
    rw [mul_comm (b (Kap15.coeff f i))]
    rfl
  · intro i
    apply AxisCut.ray_of_member u (li.ne_zero i)
    have r : (u ≫ toGrass f) = x ≫ Gr.ι e := (Category.assoc _ _ _).symm.trans hx
    rw [r,space_chart]
    exact ⟨Pi.single i 1,mulVec_single_one M i⟩

/-- `model_frame` の枠と射影束上の六点を同時に取る剰余体版。 -/
theorem residue_rays (x : model f) :
    let K := (model f).residueField x
    let b := H4.Work.T09.IndexDegree.atPoint (H4.Work.T10.Family.proj f) x
    ∃ v : Fin 6 → Fin 15 → K, LinearIndependent K v ∧
      (∀ j l, (∑ i, b (Kap15.coeff f i) * v j i * v l i) = 0) ∧
      ∀ i, ∃ t : Spec (.of K) ⟶ (Two.Ground.bundle f).Y,
        (t ≫ (Two.Ground.bundle f).f) = (model f).fromSpecResidueField x ∧
        Homogeneous.Same (row (PointCut.gamma K ∘ v i)) (Split.planeVector (t ≫ Split.project f)) :=
  model_rays _ _ (Spec.map_preimage _).symm

#print axioms model_rays
#print axioms residue_rays
end H4.Stacks433.Perp
end
