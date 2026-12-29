import H4LinesRays

/-! # 通常の Gr 上で、六平面に含まれる直線を射影束に持ち上げる -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

open H4.Generic.IncidenceChart H4.Stacks433.Two H4.Work.T05 H4.LM.Bertini
open H4.Stacks433.Homogeneous H4.Stacks433.Two.Six.Local
namespace Rays
attribute [local instance] MvPolynomial.gradedAlgebra
variable {T : Scheme.{0}}

theorem ray_ext {a b : T ⟶ B.Y} (h : a ≫ₘ B.f = b ≫ₘ B.f)
    (e : a ≫ₘ dir = b ≫ₘ dir) : a = b := by
  apply pullback.hom_ext
  · apply Universal.plane.proj_ext
    · rw [Category.assoc,Category.assoc]
      exact h
    · rw [Category.assoc,Category.assoc,pullback.condition,
        ← Category.assoc,← Category.assoc]
      exact congrArg (· ≫ₘ Head.embed ℚ 14) e
  exact e

/-- 先頭に零を加え、同次座標から直線を復元する。
    係数が単元になる局所座標を選び直す必要はない。 -/
theorem on_graph {e : Gr.Index} (x : T ⟶ Gr.chart) {i : Fin 15}
    (a : T ⟶ Spec (.of (RingAt ℚ i))) (h : Contains (x ≫ₘ Gr.ι e) (coord a)) :
    ∃ v : T ⟶ B.Y, v ≫ₘ B.f = x ≫ₘ Gr.ι e ∧ v ≫ₘ dir = a ≫ₘ chart ℚ i := by
  let u := x ≫ₘ Gr.ι e
  let g := a ≫ₘ chart ℚ i
  let q := g ≫ₘ Head.embed ℚ 14
  let w : Fin 16 → Γ(T,⊤) := Fin.cons 0 (coord a)
  have rw0 : Head.prepend (row (coord a)) = row w := by
    funext j t
    cases j using Fin.cases with
    | zero => exact (map_zero (T.presheaf.germ ⊤ t trivial).hom).symm
    | succ j => simp only [Head.prepend,Homogeneous.row,w,Fin.cons_succ]
  have hw : Same (std q) (row w) := by
    rw [← rw0]
    exact (Head.prepend_std ℚ 14 g).symm.trans (Head.prep_same (chart_row a))
  have recov : Six.Local.extend e x (pick e (row w)) = row w := by
    apply row_recovery
    rw [show (fun j : V => w j.succ) = coord a by funext j; simp [w]]
    exact @h
  have full := extend_same e x (pick_same e hw)
  rw [recov] at full
  have r := full.trans hw.symm
  have spans : Spans (pick e (std q)) := by
    apply (extend_spans e x).mp
    intro t
    obtain ⟨j,hj⟩ := std_spans q t
    exact ⟨j,(r.unit j t).mpr hj⟩
  let p := u ≫ₘ Gr.structureMap
  obtain ⟨l,⟨hl,cl⟩,_⟩ := classify p (s:=pick e (std q))
    (fun j => std_regular q (index e j)) spans
  let b := pullback.fst (projectiveMap ℚ 6) p
  let d := pullback.snd (projectiveMap ℚ 6) p
  obtain ⟨t,ht,ct⟩ := Universal.plane.make e u x (Category.comp_id _)
  let j := pullback.lift l (𝟙 T) (hl.trans (Category.id_comp _).symm)
  have jb : j ≫ₘ b = l := pullback.lift_fst ..
  have jd : j ≫ₘ d = 𝟙 T := pullback.lift_snd ..
  have ef : (j ≫ₘ t) ≫ₘ Universal.plane.projective = u := by
    rw [Category.assoc,ht,← Category.assoc]
    exact (congrArg (· ≫ₘ u) jd).trans (Category.id_comp _)
  have eq : (j ≫ₘ t) ≫ₘ Universal.plane.homogeneous = q := by
    apply Homogeneous.hom_ext (over_rat _ _)
    have c := ct.base j
    change Same (Homogeneous.read j (Six.Local.extend e (d ≫ₘ x) (std b))) _ at c
    rw [extend_read,std_read,jb,← Category.assoc,jd,Category.id_comp,std_read] at c
    rw [Category.assoc]
    exact c.symm.trans ((extend_same e x cl).symm.trans r)
  let v := pullback.lift (j ≫ₘ t) g eq
  refine ⟨v,?_,pullback.lift_snd ..⟩
  change v ≫ₘ Universal.plane.edge ≫ₘ Universal.plane.projective = u
  rw [← Category.assoc,show v ≫ₘ Universal.plane.edge = j ≫ₘ t from pullback.lift_fst ..,ef]

#print axioms on_graph
#print axioms ray_ext
end Rays
end H4.Stacks433.EulerGeometry.Lines
end
