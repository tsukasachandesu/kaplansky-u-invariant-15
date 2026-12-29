import H4TowerMiddleClosed
import H4EulerPencil
import H4ResidueHeight

/-! # 射影空間と六平面のデータを同じ超越次数六以下の体で読む -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.Two.Ground.TopNumbers
open H4.Work.T09 H4.Work.T09.Direct H4.FlagTests
namespace H4.Stacks433.EightNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

open H4.Work.T17 H4.Generic.Cycles.Low H4.LM.BaseChange H4.Tower.Cayley
namespace Middle
open H4.Stacks433.EulerGeometry
variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}} {r : ℕ}

local infixr:80 " ≫ₐ₁ " => CategoryStruct.comp

theorem eval_scalar {u : S L ⟶ X} {p : X ⟶ S K} (b : K →+* L)
    (h : u ≫ₐ₁ p = Gr.Curve.arrow b) (a : K) :
    EulerGeometry.atPoint u (EulerGeometry.constant p a) = b a := by
  apply (fieldIso L).injective
  rw [point_value,constant_pull,h]
  have e := Segre.read_spec (𝟙 (S L)) b a
  rw [Category.id_comp] at e
  unfold EulerGeometry.constant
  rw [show Segre.read (Gr.Curve.arrow b) a = _ from e]
  rfl

theorem eval_map (j : K →+* L) (u : S K ⟶ X) (a : Values X) :
    EulerGeometry.atPoint (Gr.Curve.arrow j ≫ₐ₁ u) a = j (EulerGeometry.atPoint u a) := by
  have e : EulerGeometry.read u a = EulerGeometry.constant (𝟙 (S K)) (EulerGeometry.atPoint u a) := by
    funext x
    rw [Subsingleton.elim x (pt K), ← point_value]
    rfl
  rw [← point_comp,e]
  exact eval_scalar j (Category.comp_id _) _

theorem small_tr (p : X ⟶ S F) [LocallyOfFiniteType p] (x : X) (hx : Order.height x ≤ 6) :
    ResidueHeight.tr (X.fromSpecResidueField x ≫ₐ₁ p) ≤ 6 := by
  have fin : ResidueHeight.tr (X.fromSpecResidueField x ≫ₐ₁ p) < Cardinal.aleph0 := by
    obtain ⟨Z,i,hZ,hi,rfl⟩ := existsIntegralClosure x
    rw [← ResidueHeight.tr_map p i _ (by rw [residueDegree_one];decide),
      Scheme.fromSpecResidueField,Category.assoc]
    have h := fieldDegree_one_of_surjective _ (Z.residue_surjective (genericPoint Z))
    rw [ResidueHeight.tr_finite (K := Z.functionField) (L := Z.residueField (genericPoint Z))
      (Z.fromSpecStalk (genericPoint Z) ≫ₐ₁ i ≫ₐ₁ p) _ (by rw [h];decide)]
    exact (krullDim_trdeg (i ≫ₐ₁ p)).2
  rw [ResidueHeight.tr_point p] at hx
  have a : (ResidueHeight.tr (X.fromSpecResidueField x ≫ₐ₁ p)).toNat ≤ 6 :=
    by exact_mod_cast hx
  exact (Cardinal.toNat_le_iff_le_of_lt_aleph0 fin (by simp)).mp (by simpa using a)

theorem project_down (w : X ⟶ model f) {s : Homogeneous.Family X r}
    {l : Line X} (hs : ∀ i, l.IsSection (s i)) (gen : Spans s)
    (y : X) (small : Order.height (w y) + r ≤ 6) :
    ∃ (T : Scheme.{0}) (d : X ⟶ T) (g : T ⟶ model f) (t : Homogeneous.Family T r),
      (d ≫ₐ₁ g) = w ∧ Homogeneous.Same s (Homogeneous.read d t) ∧ Spans t ∧
      LocallyOfFiniteType (g ≫ₐ₁ Family.proj f) ∧ Order.height (d y) ≤ 6 := by
  have := charZero_stage f
  obtain ⟨a,⟨ha,sa⟩,_⟩ := Homogeneous.classify (w ≫ₐ₁ Family.proj f) hs gen
  let A := space (model_qp f) r
  let d : X ⟶ A.Y := pullback.lift a w ha
  have e : (d ≫ₐ₁ A.f) = w := pullback.lift_snd _ _ _
  have c : (d ≫ₐ₁ axis (model_qp f) r) = a := pullback.lift_fst _ _ _
  refine ⟨A.Y,d,A.f,std (axis (model_qp f) r),e,?_,std_spans _,inferInstance,?_⟩
  · rwa [std_read,c]
  · have le : d y ≤ Flag.liftPoint A.f (w y) :=
      (Flag.le_lift _ _ _).mpr (le_of_eq (congrArg (fun u : X ⟶ model f => u y) e))
    refine (Order.height_mono le).trans ?_
    rw [Fiber.lift_height (charts (model_qp f) r).fibers]
    exact small

#print axioms eval_scalar
#print axioms eval_map
#print axioms small_tr
#print axioms project_down
end Middle
end H4.Stacks433.EightNine
end
