import H4TowerMiddleFunctional

/-! # 補集合上の閉点が Meets を満たすことの証明 -/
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

local infixr:80 " ≫ₐ₄ " => CategoryStruct.comp

theorem meets (π : X ⟶ S (FieldOf F 15)) (w : X ⟶ model f)
    (hw : (w ≫ₐ₄ Family.proj f) = π ≫ₐ₄ Gr.Curve.arrow (algebraMap F (FieldOf F 15)))
    {D : Y ⟶ X} {a : Y ⟶ Two.Ground.space.Y}
    (sq : IsPullback a D Two.Ground.space.f (w ≫ₐ₄ Family.forget f))
    (v : Fin (r+1) → V → F) (li : LinearIndependent F v)
    (iso : ∀ (E : Type) [Field E] [CharZero E] (b : F →+* E) (z : Fin (r+1) → E),
      Diag (b ∘ Kap15.coeff f) (combination v b z) = 0)
    (s : Homogeneous.Family X r) {ℒ : Line X} (hs : ∀ i, ℒ.IsSection (s i)) (gen : Spans s)
    (y : X) (small : Order.height (w y) + r ≤ 6)
    (off : ∀ t, D t = y →
      ¬ IsUnit (Perp.evalLine plane D a (functional v π s (Kap15.coeff f)) t)) :
    Meets 6 (Kap15.coeff f) (IndexDegree.atPoint π y) := by
  have := charZero_stage f
  obtain ⟨E,_,j,u,z,c,hu,tr,nz,nc,ev⟩ := descend_point f w hs gen y small
  let b := (Spec.preimage (u ≫ₐ₄ Family.proj f)).hom
  let P := IndexDegree.atPoint π y
  let t := X.fromSpecResidueField y
  let L := X.residueField y
  let : Algebra F E := b.toAlgebra
  let : Algebra F L := (P.comp (algebraMap F (FieldOf F 15))).toAlgebra
  have : CharZero E := (RingHom.charZero_iff b.injective).mp inferInstance
  let p : FieldOf F 15 →ₐ[F] L := ⟨P,fun _ => rfl⟩
  have hj : j.comp b = algebraMap F L :=
    scalar_triangle f (algebraMap F (FieldOf F 15)) π y w hw j u hu
  let j' : E →ₐ[F] L := ⟨j,fun x => DFunLike.congr_fun hj x⟩
  have rel : (Gr.Curve.arrow j ≫ₐ₄ u ≫ₐ₄ Family.forget f) = t ≫ₐ₄ w ≫ₐ₄ Family.forget f := by
    rw [← Category.assoc,hu,Category.assoc]
  obtain ⟨m,hm,ho,orth⟩ := read_rays f sq (functional v π s (Kap15.coeff f)) t
    (fun t' ht => off t' (ht.trans (Scheme.fromSpecResidueField_apply ..)))
    u b (Spec.map_preimage _).symm j rel
  refine ⟨E,_,_,_,p,j',m,combination v b z,rfl,?_,hm,ho,
    combination_ne v b li nz,iso E b z,?_⟩
  · change ResidueHeight.tr (u ≫ₐ₄ Family.proj f) ≤ ↑(6:ℕ)
    simpa using tr
  intro i
  have e := orth i
  have val := functional_eval v π s p t (Spec.map_preimage _).symm j b hj (coeff_ne f) z c ev
  apply mul_left_cancel₀ nc
  rw [mul_zero,← e,Subform.B,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (mul_assoc c _ (j (m i l))).symm.trans (congrArg (· * j (m i l)) (val l).symm)

#print axioms meets
end Middle
end H4.Stacks433.EightNine
end
