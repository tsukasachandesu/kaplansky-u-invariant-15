import H4TowerMiddleField

/-! # 拡大前の射影座標と六平面を閉点の剰余体へ送る -/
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

local infixr:80 " ≫ₐ₂ " => CategoryStruct.comp

theorem descend_point (w : X ⟶ model f) {s : Homogeneous.Family X r}
    {l : Line X} (hs : ∀ i, l.IsSection (s i)) (gen : Spans s)
    (y : X) (small : Order.height (w y) + r ≤ 6) :
    ∃ (E : Type) (_ : Field E) (j : E →+* X.residueField y) (u : S E ⟶ model f)
        (z : Fin (r+1) → E) (c : X.residueField y),
      (Gr.Curve.arrow j ≫ₐ₂ u) = X.fromSpecResidueField y ≫ₐ₂ w ∧
      ResidueHeight.tr (u ≫ₐ₂ Family.proj f) ≤ 6 ∧ z ≠ 0 ∧ c ≠ 0 ∧
      ∀ i, EulerGeometry.atPoint (X.fromSpecResidueField y) (s i) = c * j (z i) := by
  obtain ⟨T,d,g,t,e,st,gt,lt,ht⟩ := project_down f w hs gen y small
  let E := T.residueField (d y)
  let j := (d.residueFieldMap y).hom
  let h := T.fromSpecResidueField (d y)
  let u := X.fromSpecResidueField y
  have rel : (Gr.Curve.arrow j ≫ₐ₂ h) = u ≫ₐ₂ d :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField d y
  let z := fun i => EulerGeometry.atPoint h (t i)
  have nz : z ≠ 0 := by
    obtain ⟨i,hi⟩ := gt (h (pt E))
    exact fun he => (point_unit h (t i)).mpr hi (congrFun he i)
  have st' := st.base u
  rw [← Homogeneous.read_comp] at st'
  obtain ⟨c,hc,hv⟩ := point_of_same u (u ≫ₐ₂ d) s t st'
  refine ⟨E,_,j,h ≫ₐ₂ g,z,c,?_,?_,nz,hc,?_⟩
  · rw [← Category.assoc,rel,Category.assoc,e]
  · rw [Category.assoc]
    exact small_tr _ _ ht
  · intro i
    rw [hv,← rel,eval_map]
    rfl

theorem scalar_triangle (b : F →+* K) (p : X ⟶ S K) (y : X) (w : X ⟶ model f)
    (hw : (w ≫ₐ₂ Family.proj f) = p ≫ₐ₂ Gr.Curve.arrow b)
    (j : E →+* X.residueField y) (u : S E ⟶ model f)
    (hu : (Gr.Curve.arrow j ≫ₐ₂ u) = X.fromSpecResidueField y ≫ₐ₂ w) :
    j.comp (Spec.preimage (u ≫ₐ₂ Family.proj f)).hom =
      (IndexDegree.atPoint p y).comp b := by
  have e : (Gr.Curve.arrow j ≫ₐ₂ u ≫ₐ₂ Family.proj f) =
      (X.fromSpecResidueField y ≫ₐ₂ p) ≫ₐ₂ Gr.Curve.arrow b := by
    rw [← Category.assoc,hu,Category.assoc,hw,Category.assoc]
  unfold Gr.Curve.arrow at e
  have a := congrArg Spec.preimage e
  rw [Spec.preimage_comp,Spec.preimage_comp (X.fromSpecResidueField y ≫ₐ₂ p),
    Spec.preimage_map,Spec.preimage_map] at a
  exact congrArg (fun t => t.hom) a

#print axioms descend_point
#print axioms scalar_triangle
end Middle
end H4.Stacks433.EightNine
end
