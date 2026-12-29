import H4EighthLinear
import H4Work05FiberLevels

/-! # 一般点の六枠から無限遠を最終座標とする射影線形写像を作る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Work.T04.Hyperplane
open H4.LM (projectiveSpace projectiveMap)
open H4.Stacks433.Homogeneous
namespace H4.Work.T05.OnFiber.Projective
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {K F : Type} [Field K] [Field F]

abbrev sixLevel := level 6 le_rfl

/-- 体上の点は一つの Gr チャートに入る。六列の選択を同じ塔で表現する。 -/
theorem frame_over_field (t : Spec (.of K) ⟶ scheme) :
    ∃ b : Spec (.of K) ⟶ sixLevel.X, b ≫ₘ sixLevel.s.π = t := by
  obtain ⟨i,y,hy⟩ := Gr.cover.exists_eq (t (genericPoint (Spec (.of K))))
  have hr : Set.range t ⊆ Set.range (Gr.cover.f i) := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (genericPoint (Spec (.of K)))]
    exact ⟨y,hy⟩
  let u := IsOpenImmersion.lift (Gr.cover.f i) t hr
  let A := Taut.basis i u
  let B : Diagonal.Mat Γ(Spec (.of K),⊤) :=
    Matrix.of fun j l => if h : l.val < 6 then A j ⟨l.val,h⟩ else 0
  have e : T05.first B = A := by
    ext j l
    exact dif_pos l.isLt
  have h : IsBasis t (T05.first B) := by
    rw [e,← IsOpenImmersion.lift_fac (Gr.cover.f i) t hr]
    change IsBasis (u ≫ₘ Gr.cover.f i) (Taut.basis i u)
    have hb : IsBasis ((u ≫ₘ part i) ≫ₘ Gr.ι (perm i)) A :=
      basis_frame (perm i) (u ≫ₘ part i)
    rw [Category.assoc] at hb
    intro T v j y he
    exact hb v j y he
  obtain ⟨b,hb,_⟩ := sixLevel.good.lift t B h
  exact ⟨b,hb.1⟩

abbrev rot : Fin 7 → Fin 7 := Fin.cons (Fin.last 6) (fun j => j.castSucc)

theorem rot_onto : Function.Surjective rot := by
  intro j
  cases j using Fin.lastCases with
  | last => exact ⟨0,rfl⟩
  | cast j => exact ⟨j.succ,Fin.cons_succ ..⟩

abbrev sixPlane (K : Type) [Field K] := projectiveSpace K 6
abbrev sixCoords (K : Type) [Field K] : H4.Stacks433.Homogeneous.Family (sixPlane K) 6 :=
  fun j => std (𝟙 (sixPlane K)) (rot j)

theorem six_spans : Spans (sixCoords K) := by
  intro x
  obtain ⟨l,hl⟩ := std_spans (𝟙 (sixPlane K)) x
  obtain ⟨j,hj⟩ := rot_onto l
  exact ⟨j,by rw [← hj] at hl; exact hl⟩

variable (b : Spec (.of K) ⟶ sixLevel.X)
abbrev sixBase := projectiveMap K 6 ≫ₘ b
abbrev projectRow := linear sixLevel.s (6 : I) (sixBase b) (sixCoords K)

def sixSections : Fin 16 → (bundle (𝟙 (sixPlane K))).Section :=
  Fin.cons (sectionAt (𝟙 (sixPlane K)) (Fin.last 6)) fun l =>
    weighted (fun j : Fin (6:I).val => sixLevel.s.cols (sixBase b) l (prior (6:I) j))
      fun j => sectionAt (𝟙 (sixPlane K)) (rot j.succ)

theorem six_eqn : (fun l => (sixSections b l).eqn) = projectRow b := by
  funext l x
  cases l using Fin.cases with
  | zero => rfl
  | succ l =>
    simp only [sixSections,projectRow,linear,Fin.cons_succ,weighted_eqn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [padAt,dif_pos (show j.val < 6 from j.isLt)]
    rfl

/-- 写像先の体は K に制限しない。これは定義体 F の射影閉包に使う。 -/
theorem generic_map (s : Spec (.of K) ⟶ Spec (.of F)) :
    ∃ g : sixPlane K ⟶ projectiveSpace F 15,
      g ≫ₘ projectiveMap F 15 = projectiveMap K 6 ≫ₘ s ∧
      Same (projectRow b) (std g) ∧
      Nonempty (Frames.FrameChange (bundle g) (bundle (𝟙 (sixPlane K)))) ∧
      ∀ x, Associated ((sectionAt g 0).eqn x) ((lastSection K).eqn x) := by
  have fresh : FreshThrough sixLevel.s (6:I).val := sixLevel.good.fresh
  have gen : Spans (projectRow b) :=
    linear_spans sixLevel.s (sixBase b) fresh le_rfl six_spans
  obtain ⟨g,⟨hg,h⟩,_⟩ := classify (projectiveMap K 6 ≫ₘ s)
    (L:=H4.Work.T04.asLine (bundle (𝟙 (sixPlane K)))) (s:=projectRow b)
    (by rw [← six_eqn]; exact fun l => section_line _) gen
  refine ⟨g,hg,h,change_of_sections (sectionAt g) (sixSections b) ?_ ?_,fun x => ?_⟩
  · rw [six_eqn]; exact gen
  · rw [six_eqn]; exact h.symm
  · obtain ⟨u,hu⟩ := h x
    exact ⟨u,(mul_comm _ _).trans (hu 0).symm⟩

theorem generic_cancel {g : sixPlane K ⟶ projectiveSpace F 15} (h : Same (projectRow b) (std g))
    {T : Scheme.{0}} {r t : T ⟶ sixPlane K}
    (hb : r ≫ₘ projectiveMap K 6 = t ≫ₘ projectiveMap K 6)
    (e : r ≫ₘ g = t ≫ₘ g) : r = t := by
  apply H4.Stacks433.Homogeneous.hom_ext hb
  have hr := h.base r
  have ht := h.base t
  rw [projectRow,linear_read,std_read,e,sixBase,← Category.assoc,hb,Category.assoc] at hr
  rw [projectRow,linear_read,std_read] at ht
  have fresh : FreshThrough sixLevel.s (6:I).val := sixLevel.good.fresh
  have p := linear_reflect sixLevel.s _ fresh le_rfl (hr.trans ht.symm)
  intro x
  obtain ⟨u,hu⟩ := p x
  refine ⟨u,fun j => ?_⟩
  obtain ⟨l,rfl⟩ := rot_onto j
  have d : read r (std (𝟙 (sixPlane K))) (rot l) x =
      u.val * read t (std (𝟙 (sixPlane K))) (rot l) x := hu l
  rwa [std_read,std_read,Category.comp_id,Category.comp_id] at d

#print axioms frame_over_field
#print axioms generic_map
#print axioms generic_cancel
end H4.Work.T05.OnFiber.Projective
end
