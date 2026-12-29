import H4EulerAxisTransport
import H4EulerAxisClass

/-!
# T17 の有限分裂体上の入射集合

標準開の六列による比較を経て、分裂後に初めて定義される方向を含め
全ての分裂枠で T17 の入射類の 2 倍を計算する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.AxisCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.Work.T17 H4.Orthogonal H4.Orthogonal.BigCell
open H4.Stacks433.Two.Ground.Split H4.Stacks433.Homogeneous
open PointCut H4.Stacks433.EulerGeometry.LocalCut
attribute [local instance] noethStage stageIntegral rootsChar
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}

open H4.LM.BaseChange
variable (f : K₀ →+* F) (e : BigCell.Frame (Diag (Family.inclusion f ∘ coeff f)) 5)

theorem incident_model :
    (Work.T17.family f e).incident = locus ((Family.inclusion f).comp f) (direction e) := by
  let g := (Family.inclusion f).comp f
  let p := splitMap f
  have forget : p ≫ₘ groundProjection f = groundProjection g := map_forget f _ rfl
  ext y
  rw [in_locus,Tautological.incident,Set.mem_ofPred_eq,line_iff]
  have direc : direction ((Work.T17.family f e).frame y) = atResidue (Family.proj g) y ∘ direction e :=
    (e.over (atResidue (Family.proj g) y)).choose_spec.1
  rw [direc]
  have eq : ((Work.T17.family f e).quot y).toSubmodule = Work.T17.space
      ((model g).fromSpecResidueField y ≫ₘ toGrass g) := by
    change (liftQuotient (atResidue (Family.proj f) (p y)) (p.residueFieldMap y).hom
      (Work.T17.quotientAt (Family.proj f) (groundProjection f) (p y))).toSubmodule = _
    rw [quotient_space]
    have h : Spec.map (CommRingCat.ofHom (p.residueFieldMap y).hom) ≫ₘ
        (model f).fromSpecResidueField (p y) = (model g).fromSpecResidueField y ≫ₘ p :=
      p.SpecMap_residueFieldMap_fromSpecResidueField y
    rw [Category.assoc _ (groundProjection f) Gr.groundPlane,
      ← Category.assoc _ ((model f).fromSpecResidueField (p y)),h,
      Category.assoc _ p,← Category.assoc p,forget]

  rw [eq]

theorem split_class_eq :
    splitIncidence f e = incidence ((Family.inclusion f).comp f) (direction e) := by
  rw [splitIncidence,incident_model]
  rfl

theorem family_chern :
    let g := (Family.inclusion f).comp f
    Q g 8 (basePoint g) = (2:ℤ) • splitIncidence f e := by
  rw [split_class_eq]
  exact eighth (f:=(Family.inclusion f).comp f) e

#print axioms incident_model
#print axioms split_class_eq
#print axioms family_chern

end H4.Stacks433.Two.Ground.AxisCut
end
