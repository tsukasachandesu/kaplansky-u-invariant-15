import H4EulerOrigin
import H4EulerFiveAtlas

/-!
# 六平面の射影化と射影閉包の比較

超平面切断の支持を、各点の上にある無限遠のファイバーの一般点で決定する。
五回の超平面切断と押し出しで係数を正規化し、整数係数のまま比較する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.T06
open H4.Generic.Cycles.Diagonal
open H4.Work.FlagProbe
open H4.Generic H4.Generic.IncidenceChart H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Six.Local.Plane
local infixr:80 " ≫ₘ " => CategoryStruct.comp


open H4.Work.T04.Hyperplane H4.Stacks433.Homogeneous
variable {K : Type} [Field K] (z : Plane K)

theorem edge_support (y : z.closure) :
    ¬ IsUnit ((sectionAt z.homogeneous 0).eqn y) ↔ y ∈ Set.range z.edge := by
  constructor
  · intro hy
    let f := z.closure.fromSpecResidueField y
    have h : std (f ≫ₘ z.homogeneous) 0 = 0 := by
      rw [← std_read]
      exact read_zero_of_nonunit _ hy
    obtain ⟨w,hw⟩ := (z.at_infinity _).mp h
    let t : Spec (.of (z.closure.residueField y)) := default
    refine ⟨w t,?_⟩
    rw [← Scheme.Hom.comp_apply,hw]
    exact Scheme.fromSpecResidueField_apply y t
  rintro ⟨t,rfl⟩ h
  have e := (z.at_infinity z.edge).mpr ⟨𝟙 _,Category.id_comp _⟩
  rw [← std_read] at e
  have w : IsUnit (Homogeneous.read z.edge (std z.homogeneous) 0 t) :=
    (read_unit _ _ _).mpr h
  rw [e,Pi.zero_apply] at w
  exact not_isUnit_zero w

variable [CharZero K] [AlgebraicGeometry.IsNoetherian z.Y] [Smooth z.field]
    [IsIntegral z.Y] (q : QuasiProjective (z.projective ≫ₘ z.field))

def raySource : Source z.field :=
  have := z.ray_charts.smooth
  have := z.ray_charts.integral
  have : IsProper z.rays := z.ray_charts.property _ (properProjectiveMap K 5)
  { Y := z.atInfinity
    f := z.rays
    integral := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian z.rays
    qp := by
      obtain ⟨n,h,hh,e⟩ := q
      exact ⟨n,z.edge ≫ₘ h,inferInstance,by rw [Category.assoc,e,Category.assoc]; rfl⟩ }

instance : Smooth (z.raySource q).f := z.ray_charts.smooth
instance : GeometricallyIntegral (z.raySource q).f := z.ray_charts.integral

#print axioms edge_support
#print axioms raySource

private theorem prime_section (m : ℤ) (x : z.Y) :
    ∃ k : ℤ, c₁ (z.source q) m z.hyper (pullB (z.source q) m (prime m x)) =
      k • closedPush z.edge m (pullB (z.raySource q) m (prime m x)) := by
  have : Smooth z.projective := z.charts.smooth
  have : GeometricallyIntegral z.projective := z.charts.integral
  have : Smooth z.rays := z.ray_charts.smooth
  have : GeometricallyIntegral z.rays := z.ray_charts.integral
  have : AlgebraicGeometry.IsNoetherian z.closure := source_noetherian _ (z.source q)
  have := source_noetherian _ (z.source q)
  have := source_noetherian _ (z.raySource q)
  let a := sectionAt z.homogeneous 0
  let u := Flag.liftPoint z.projective x
  let v := Flag.liftPoint z.rays x
  have nz : IsUnit (a.eqn u) := by
    by_contra bad
    obtain ⟨t,ht⟩ := (z.edge_support u).mp bad
    have ho : z.origin x ≤ u := by
      apply (Flag.le_lift _ _ _).mpr
      rw [← Scheme.Hom.comp_apply,projection_origin]
      exact le_rfl
    rw [← ht] at ho
    exact (z.edge_support _).mpr (closed_specializations z.edge ho) (z.origin_unit x)
  have upper : z.edge v < u := by
    apply lt_of_le_not_ge
    · exact (Flag.le_lift _ _ _).mpr (Flag.projection z.rays x).le
    intro h
    exact (z.edge_support u).mpr (closed_specializations z.edge h) nz
  let D := a.data u nz
  have hc : D.cycle = Finsupp.single (z.edge v) (D.cycle (z.edge v)) := by
    ext y
    by_cases h : y = z.edge v
    · subst y
      rw [Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne h]
    by_cases e : y ⋖ u
    · rw [D.atPoint e]
      have one : Ideal.span {D.eqn y} = ⊤ := by
        apply Ideal.span_singleton_eq_top.mpr
        by_contra bad
        obtain ⟨w,rfl⟩ := (z.edge_support y).mp bad
        have le : w ≤ v := (Flag.le_lift _ _ _).mpr ((Flag.le_lift z.projective _ x).mp e.1.le)
        have le' : z.edge w ≤ z.edge v := le.map z.edge.continuous
        exact e.2 (lt_of_le_not_ge le' fun b => h (Specializes.antisymm b le').eq) upper
      unfold colength
      rw [one]
      simp
    exact D.away e
  refine ⟨D.cycle (z.edge v),?_⟩
  have eq : closedPush z.edge m (prime m v) = prime m (z.edge v) :=
    closedPush_single _ _ _ _
  rw [pullB,pullB,flatPull_prime,flatPull_prime]
  change c₁ (z.source q) m z.hyper (prime m u) = _ • closedPush z.edge m (prime m v)
  rw [eq,c₁,hyper,Work.T04.first_asLine,
    Work.T04.first_prime,← z.O1.firstPrime_eq m a nz,CutData.classOf]
  change cl m D.cycle = _ • cl m (Finsupp.single (z.edge v) 1)
  rw [← map_zsmul,Finsupp.smul_single,zsmul_eq_mul,Int.cast_id,mul_one]
  exact congrArg (cl m) hc

#print axioms prime_section

theorem edge_moment (m : ℤ) (i : ℕ) (x : CH z.Y m) :
    sendAt m (z.source q) ((c₁ (z.source q) m z.hyper ^ i)
      (closedPush z.edge m (pullB (z.raySource q) m x))) =
      momAt m (z.raySource q) z.rayLine i x := by
  have := source_noetherian _ (z.source q)
  have := source_noetherian _ (z.raySource q)
  have : AlgebraicGeometry.IsNoetherian z.closure := source_noetherian _ (z.source q)
  have : AlgebraicGeometry.IsNoetherian z.atInfinity := source_noetherian _ (z.raySource q)
  let w := pullB (z.raySource q) m x
  have push (j : ℕ) : (c₁ (z.source q) m z.hyper ^ j) (closedPush z.edge m w) =
      closedPush z.edge m ((c₁ (z.raySource q) m z.rayLine ^ j) w) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ']
      change c₁ (z.source q) m z.hyper
        ((c₁ (z.source q) m z.hyper ^ j) (closedPush z.edge m w)) = _
      rw [ih]
      exact (first_closed z.hyper q m z.edge
        (by rw [← Category.assoc]; exact (z.raySource q).qp) _).symm
  rw [push,← properPush_eq_closedPush]
  exact DFunLike.congr_fun (properPush_comp z.edge (z.source q).f
    (divisorCriterion_closed _) (Work.T03.descend _ _) m).symm _

/-- 切断の係数は両側を五回切って戻すと消去できる。次数や剰余環に依存しない。 -/
theorem edge_class (m : ℤ) (x : CH z.Y m) :
    c₁ (z.source q) m z.hyper (pullB (z.source q) m x) =
      closedPush z.edge m (pullB (z.raySource q) m x) := by
  let H := c₁ (z.source q) m z.hyper
  let p := pullB (z.source q) m
  let r := pullB (z.raySource q) m
  let g := (sendAt m (z.source q)).comp (H^5)
  let e := (closedPush z.edge m).comp r
  have down (w : CH z.Y m) : g (e w) = w :=
    (z.edge_moment q m 5 w).trans ((normalized_at m _ _ z.ray_charts.fibers).2 w)
  have up (w : CH z.Y m) : g (H (p w)) = w := by
    have h := (normalized_at m (z.source q) z.hyper z.charts.fibers).2 w
    change sendAt m (z.source q) ((H^6) (p w)) = w at h
    rw [show (6 : ℕ) = 5+1 from rfl,pow_succ] at h
    exact h
  have eq : H.comp p = e := by
    apply ext_prime
    intro t
    obtain ⟨k,h⟩ := z.prime_section q m t
    change H (p (prime m t)) = k • e (prime m t) at h
    have a := up (prime m t)
    rw [h,map_zsmul,down] at a
    rw [AddMonoidHom.comp_apply,h,← map_zsmul,a]
    rfl
  exact DFunLike.congr_fun eq x

theorem ray_moment (m : ℤ) (j : ℕ) :
    momAt m (z.raySource q) z.rayLine j = momAt m (z.source q) z.hyper (j+1) := by
  apply DFunLike.ext
  intro x
  rw [← z.edge_moment q,← z.edge_class q]
  unfold momAt
  rw [pow_succ]
  rfl

#print axioms edge_moment
#print axioms edge_class
#print axioms ray_moment

variable [QuasiCompact z.field]

theorem ray_segre :
    A4.segreSeries (z.raySource q) z.rayLine 5 = z.moments q := by
  funext d i
  apply series_ext
  rw [moments,segre (z.raySource q) _ z.ray_charts,segre (z.source q) _ z.charts]
  exact (z.ray_moment q 0 (5+i)).trans
    (congrArg (momAt 0 (z.source q) z.hyper) (show 5+i+1 = 6+i by omega))

theorem ray_classes :
    classes (z.raySource q) z.rayLine 5 = z.tautological q := by
  exact congrArg Stacks.Chow.gradedRightInv (z.ray_segre q)

theorem ray_euler (m : ℤ) (x : CH z.Y m) :
    ∑ j ∈ Finset.range 7, (c₁ (z.raySource q) m z.rayLine ^ (6-j))
      (pullB (z.raySource q) m (A3.act z.field m (z.tautological q) j x)) = 0 := by
  rw [← z.ray_classes q]
  exact graded_euler (z.raySource q) z.rayLine z.ray_charts m x

theorem ray_six :
    EulerSix (z.raySource q) z.rayLine (A3.act z.field 0 (z.tautological q)) := by
  rw [← z.ray_classes q]
  exact graded_euler_six _ _ z.ray_charts

#print axioms ray_segre
#print axioms ray_classes
#print axioms ray_euler
#print axioms ray_six

end Six.Local.Plane
end H4.Stacks433.Two
end
