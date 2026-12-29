import H4EulerPolarSpace

/-! # 射影座標の引き戻しと、超平面切断の局所表示

任意の試験スキームでの表現性を保つ。局所座標は開被覆ごとに異なってよい。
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

open H4.Stacks433.Homogeneous H4.Stacks433.EulerGeometry.Polar H4.Stacks433
variable {X Y T D Z : Scheme.{0}} {n : ℕ}

theorem base_coordinates {π : Y ⟶ X} {a : Z ⟶ Y} {b : Z ⟶ T} {u : T ⟶ X}
    (sq : IsPullback a b π u) {y : Family Y n} (rep : Homogeneous.Represents π y) :
    Homogeneous.Represents b (Homogeneous.read a y) := by
  intro R f L v hv gv
  obtain ⟨g,⟨hg,he⟩,uniq⟩ := rep R (f ≫ u) L v hv gv
  refine ⟨sq.lift g f hg,⟨sq.lift_snd ..,by rw [← Homogeneous.read_comp,sq.lift_fst]; exact he⟩,?_⟩
  rintro w ⟨hw,sw⟩
  apply sq.hom_ext
  · rw [sq.lift_fst]
    apply uniq
    exact ⟨by rw [Category.assoc,sq.w,← Category.assoc,hw],by rw [Homogeneous.read_comp]; exact sw⟩
  · rw [sq.lift_snd,hw]

theorem cut_chart {π : Y ⟶ X} {u : T ⟶ X} {j : D ⟶ Y} [Mono j]
    {x : Family T n} {y : Family (pullback π u) n}
    (rep : Homogeneous.Represents (pullback.snd π u) y)
    (eq : ∀ {R : Scheme.{0}} (g : R ⟶ pullback π u),
      Polar.form (Homogeneous.read (g ≫ pullback.snd π u) x) (Homogeneous.read g y) = 0 ↔
        ∃ w : R ⟶ D, (w ≫ j) = g ≫ pullback.fst π u) :
    let a := pullback.fst (j ≫ π) u
    let b := pullback.snd (j ≫ π) u
    let i := pullback.lift (a ≫ j) b (by rw [Category.assoc]; exact pullback.condition)
    Polar.Incidence b x (Homogeneous.read i y) := by
  let a := pullback.fst (j ≫ π) u
  let b := pullback.snd (j ≫ π) u
  let i := pullback.lift (a ≫ j) b (by rw [Category.assoc]; exact pullback.condition)
  have ia : (i ≫ pullback.fst π u) = a ≫ j := pullback.lift_fst ..
  have ib : (i ≫ pullback.snd π u) = b := pullback.lift_snd ..
  refine ⟨?_,?_⟩
  · exact (show Polar.form (Homogeneous.read b x) (Homogeneous.read i y) = 0 by
      rw [← ib];exact (eq i).mpr ⟨a,ia.symm⟩)
  intro R f L v hv gv hv0
  obtain ⟨g,⟨hg,he⟩,uniq⟩ := rep R f L v hv gv
  obtain ⟨w,hw⟩ := (eq g).mp (by rw [hg];exact form_zero _ he.symm hv0)
  have hw' : (w ≫ j ≫ π) = f ≫ u := by
    rw [← Category.assoc,hw,Category.assoc,pullback.condition,← Category.assoc,hg]
  let h := pullback.lift w f hw'
  have ha : (h ≫ a) = w := pullback.lift_fst ..
  have hb : (h ≫ b) = f := pullback.lift_snd ..
  have hi : (h ≫ i) = g := by
    apply pullback.hom_ext
    · rw [Category.assoc,ia,← Category.assoc,ha,hw]
    · rw [Category.assoc,ib,hb,hg]
  refine ⟨h,⟨hb,by rw [← Homogeneous.read_comp,hi]; exact he⟩,?_⟩
  rintro p ⟨hp,sp⟩
  have ep : (p ≫ i) = g := uniq _ ⟨by rw [Category.assoc,ib]; exact hp,
    by rw [Homogeneous.read_comp]; exact sp⟩
  apply pullback.hom_ext
  · apply (cancel_mono j).mp
    change ((p ≫ a) ≫ j) = (h ≫ a) ≫ j
    rw [Category.assoc,Category.assoc,← ia,← Category.assoc,ep,← hi,Category.assoc]
  · exact hp.trans hb.symm

#print axioms base_coordinates
#print axioms cut_chart
end H4.Stacks433.Perp
end
