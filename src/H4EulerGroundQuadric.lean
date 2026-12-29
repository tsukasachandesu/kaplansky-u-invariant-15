import H4EulerInitialCuts
import H4EulerInfinity

/-!
# 初期体から引き戻した五次元射影束の二次式

先頭座標を零にした射影束では、残りの十五の座標は各点で同時に消えない。
初期体上の等方条件を使い、任意の拡大体の剰余体で二次式を得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Work.T04.Hyperplane
open H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
attribute [local instance] noethStage stageIntegral rootsChar
local instance : AlgebraicGeometry.IsNoetherian Gr.ground := Diagonal.noeth Gr.groundMap
local instance : IsIntegral Gr.ground := integral_ground

namespace Split
open H4.Stacks433.Eighth.ComplexModel (in_plane germ_on)
open H4.Stacks433.Eighth.ComplexModel.Coordinates (valueAt)

theorem ground_equation {T : Scheme.{0}} (f : T ⟶ Gr.ground) {v : V → Γ(T,⊤)}
    (h : Contains (f ≫ₘ Gr.groundPlane) v) :
    ∑ i, Segre.read (f ≫ₘ Gr.groundMap) (coeff₀ i) * v i ^ 2 = 0 := by
  have orth : Gr.orthogonal (Gr.form (f ≫ₘ Gr.groundMap)) (f ≫ₘ Gr.groundPlane) := by
    intro Z w i y e
    have b := Gr.ground_valid (w ≫ₘ f) i y (by rw [Category.assoc]; exact e)
    rw [Gr.form_comp]
    rw [Scheme.Hom.comp_appTop] at b
    exact b
  have a : v ⬝ᵥ (Gr.form (f ≫ₘ Gr.groundMap) *ᵥ v) = 0 := in_plane orth h
  refine Eq.trans ?_ a
  apply Finset.sum_congr rfl
  intro j _
  rw [Gr.form,Matrix.mulVec_diagonal]
  change Segre.read (f ≫ₘ Gr.groundMap) (coeff₀ j) * v j ^ 2 =
    v j * (Segre.read (f ≫ₘ Gr.groundMap) (coeff₀ j) * v j)
  ring

abbrev sectionAtGround (i : V) : plane.O1.Section := sectionAt plane.homogeneous i.succ
abbrev scalar₀ := closure.f ≫ₘ Gr.groundMap

theorem stalk_equation (x : plane.closure) :
    ∑ j, plane.closure.presheaf.germ ⊤ x trivial (Segre.read scalar₀ (coeff₀ j)) *
      (sectionAtGround j).eqn x ^ 2 = 0 := by
  let g := plane.homogeneous
  let W := chartAt g x
  have hx : x ∈ W := (exists_chart g x).choose_spec
  let j := idx g x
  let h : W ≤ Hyperplane.patch g j := le_rfl
  let a := Hyperplane.lift g h
  let v : V → Γ(W,⊤) := fun k => Segre.coord a k.succ
  let F := (plane.closure.presheaf.germ W x hx).hom.comp W.topIso.hom.hom
  have same (z : Γ(plane.closure,⊤)) : F (W.ι.appTop.hom z) =
      plane.closure.presheaf.germ ⊤ x trivial z := germ_on W x hx z
  have b : Contains ((W.ι ≫ₘ closure.f) ≫ₘ Gr.groundPlane) v := by
    rw [Category.assoc]
    exact plane.chart_vector W.ι a (Hyperplane.lift_chart g h)
  have e := ground_equation (W.ι ≫ₘ closure.f) b
  rw [Category.assoc] at e
  have w := congrArg F e
  rw [map_sum,map_zero] at w
  refine Eq.trans ?_ w
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,Segre.read_comp W.ι scalar₀,same]
  rfl

#print axioms ground_equation
#print axioms stalk_equation

variable {F : Type} [Field F] (f : K₀ →+* F)

abbrev project : (bundle f).Y ⟶ plane.closure := top f ≫ₘ plane.edge
abbrev scalar := (bundle f).f ≫ₘ Family.proj f
abbrev frame := plane.O1.pull (project f)
abbrev axis (i : V) : (frame f).Section := (sectionAtGround i).pull (project f)

theorem project_base :
    project f ≫ₘ scalar₀ = scalar f ≫ₘ Spec.map (CommRingCat.ofHom f) := by
  rw [project,scalar₀,Category.assoc,← Category.assoc plane.edge]
  exact ((Ground.square f).paste_vert (model_ground_square f)).w

abbrev residueAt (x : (bundle f).Y) : LocalRing (project f x) →+* kappa x :=
  (IsLocalRing.residue _).comp ((project f).stalkMap x).hom

theorem scalar_value (x : (bundle f).Y) (d : K₀) :
    residueAt f x (plane.closure.presheaf.germ ⊤ (project f x) trivial (Segre.read scalar₀ d)) =
      valueAt (scalar f) x (f d) := by
  have a : (project f).appTop (Segre.read scalar₀ d) = Segre.read (scalar f) (f d) := by
    exact (Segre.read_comp (project f) scalar₀ d).symm.trans
      ((congrArg (fun u => Segre.read u d) (project_base f)).trans (Segre.read_spec (scalar f) f d))
  change IsLocalRing.residue _ (((project f).stalkMap x).hom _) =
    IsLocalRing.residue _ ((bundle f).Y.presheaf.germ ⊤ x trivial (Segre.read (scalar f) (f d)))
  rw [← a]
  exact congrArg (IsLocalRing.residue _) ((project f).germ_stalkMap_apply ⊤ x trivial _)

theorem axes_equation (x : (bundle f).Y) :
    ∑ i, valueAt (scalar f) x (coeff f i) * val (axis f i) x ^ 2 = 0 := by
  have e := congrArg (residueAt f x) (stalk_equation (project f x))
  rw [map_zero,map_sum] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,scalar_value]
  rw [axis,val,Frames.Section.pull_eqn]
  rfl

theorem axes_nonzero (x : (bundle f).Y) : ∃ i : V, val (axis f i) x ≠ 0 := by
  have e : Homogeneous.read (project f) (std plane.homogeneous) 0 = 0 := by
    rw [std_read]
    exact (plane.at_infinity _).mpr ⟨top f,rfl⟩
  obtain ⟨i,hi⟩ := (std_spans plane.homogeneous).base (project f) x
  cases i using Fin.cases with
  | zero =>
    rw [e,Pi.zero_apply] at hi
    exact (not_isUnit_zero hi).elim
  | succ i =>
    exact ⟨i,(nz _ _).mpr (by rw [axis,Frames.Section.pull_eqn]; exact hi)⟩

#print axioms project_base
#print axioms axes_equation
#print axioms axes_nonzero

end Split
end H4.Stacks433.Two.Ground
end
