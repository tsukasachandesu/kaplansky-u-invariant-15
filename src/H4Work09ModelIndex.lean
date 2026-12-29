import H4Work09IndexDegree
import H4Work10ChernGround
import H4SpreadSource

/-! # 対角模型の各点の剰余体における六本の全等方枠と次数整除性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Kap15
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr H4.Work.T10.Family
namespace H4.Work.T09.IndexDegree
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {F L : Type} [Field F] [Field L] (f : K₀ →+* F)

theorem chart_frame (e : Gr.Index) (b : Fin 15 → L) (x : Matrix W U L)
    (hx : Gr.Curve.IsFrame e b x) :
    ∃ v : Fin 6 → Fin 15 → L, LinearIndependent L v ∧
      ∀ j l, (∑ i, b i * v j i * v l i) = 0 := by
  let M := (graph x).submatrix e.symm id
  refine ⟨fun i j => M j i,?_,?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro g h i
    have a := congrFun h (e (.inl i))
    simpa [M,Finset.sum_apply,Pi.smul_apply,graph,Matrix.one_apply] using a
  · intro j l
    have a : Mᵀ * diagonal b * M = 0 := (Gr.Curve.chart_eq e b x).mpr hx
    have t := congrArg (fun A : Matrix U U L => A j l) a
    rw [Matrix.mul_apply] at t
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.zero_apply] at t
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) t
    rw [mul_comm (b i)]

theorem ground_frame (p : Spec (.of L) ⟶ ground) (b : F →+* L)
    (eq : p ≫ₛ groundMap = Gr.Curve.arrow (b.comp f)) :
    HasFrame (m:=7) (Kap15.coeff f) b 6 := by
  obtain ⟨e,j,hj⟩ := T17.on_chart (p ≫ₛ groundPlane)
  have hf := Gr.Curve.values_at e p j hj
  have h : (Gr.Curve.down L).comp (H4.LM.Segre.read (p ≫ₛ groundMap)) = b.comp f := by
    rw [eq]
    unfold Gr.Curve.down Gr.Curve.arrow H4.LM.Segre.read
    rw [← Scheme.ΓSpecIso_inv_naturality,← CommRingCat.hom_comp,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  have hh : (fun i => Gr.Curve.down L (H4.LM.Segre.read (p ≫ₛ groundMap) (coeff₀ i))) =
      fun i => b (Kap15.coeff f i) := funext fun i => DFunLike.congr_fun h (coeff₀ i)
  rw [hh] at hf
  exact chart_frame _ _ _ hf

theorem model_frame (x : model f) :
    HasFrame (m:=7) (Kap15.coeff f) (atPoint (proj f) x) 6 := by
  let s := (model f).fromSpecResidueField x
  apply ground_frame f (s ≫ₛ T17.groundProjection f)
  rw [Category.assoc,T17.projection_over,← Category.assoc]
  have e : Gr.Curve.arrow (atPoint (proj f) x) = s ≫ₛ proj f := Spec.map_preimage _
  rw [← e]
  exact (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom (atPoint (proj f) x))).symm

theorem model_point (x : model f) {h : ℕ} (idx : IndexBound F h (EvenAlg (Kap15.coeff f))) :
    2^(h-1) ∣ residueDegree (proj f) x := by
  have := charZero_stage f
  rw [← point_degree]
  exact frame_dvd (m:=7) (k:=6) (coeff_ne f) idx _ (model_frame f x) (by decide)

open H4.LM H4.Work.T05.Plucker in
theorem model_proper : IsProper (proj f) := by
  classical
  have := charZero_stage f
  let : Nonempty Gr.Index := ⟨finSumFinEquiv⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=Gr.Index)).ne'
  let c := Fintype.equivFinOfCardEq hn
  have h : Represents (Kap15.coeff f) (proj f) (T17.toGrass f) := by
    refine ⟨?_, fun x v => T17.classify f _ x v⟩
    rw [T17.diag_model,← T17.projection_over]
    exact @T17.universal (model f) (T17.groundProjection f)
  have := closed c _ _ _ h
  have := properProjectiveMap F n
  rw [← overBase c (proj f) (T17.toGrass f)]
  infer_instance

attribute [local instance] model_proper

theorem model_degree (desc : DivisorCriterion (proj f))
    {h : ℕ} (idx : IndexBound F h (EvenAlg (Kap15.coeff f))) (z : CH (model f) 0) :
    (2 : ℤ)^(h-1) ∣ cycleDegree (proj f) desc z := by
  have := charZero_stage f
  exact degree_dvd (m:=7) (k:=6) (proj f) desc (coeff_ne f) idx (by decide)
    (fun x _ => model_frame f x) z

#print axioms model_point
#print axioms model_frame
#print axioms model_proper
#print axioms model_degree
end H4.Work.T09.IndexDegree
end
