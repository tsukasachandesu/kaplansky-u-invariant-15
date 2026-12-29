import H4BGap
import H4BParityPencil

/-!
# B3・B6　中間の底から引き戻した直線束列と一次補正

Y → W → P の最初の射で先に次元差を調べる。引き戻した直線束の本数に
よらず、一次の法 2 の消滅を W 上で判定できる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 280000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] {W Y : Source p}
    (g : Y.Y ⟶ W.Y) [IsProper g] (e : g ≫ₘ W.f = Y.f)

omit [IsIntegral P] in
include e in
theorem project_pulled_lines (desc : DivisorCriterion g) (ls : List (Line W.Y))
    (z : Carrier Y.Y) :
    Work.T06.lift (properPush g desc 8) (Work.T06.act Y (ls.map (Line.pull g)) z) =
      Work.T06.act W ls (Work.T06.lift (properPush g desc 8) z) := by
  have := source_noetherian p W
  let U := overSource (W:=W) (Y:=Y) g e
  have proj (l : Line W.Y) (x : CH Y.Y 8) :
      properPush g desc 8 (c₁ Y 8 (l.pull g) x) = c₁ W 8 l (properPush g desc 8 x) :=
    Work.T06.projection W.qp U (Work.T03.principal_norm (W.f ≫ₘ p) U.f) desc 8 l x
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    exact (H_project (properPush g desc 8) _ _ (proj l) _).trans
      (congrArg (H (c₁ W 8 l)) ih)

omit [IsIntegral P] in
private theorem act_parity (V : Source p) (ls : List (Line V.Y)) (z : Carrier V.Y)
    (hz : z.1 = 0) (ht : residue 2 (by decide) z.2.1 = 0) :
    (Work.T06.act V ls z).1 = 0 ∧
    residue 2 (by decide) (Work.T06.act V ls z).2.1 = 0 := by
  have := source_noetherian p V
  induction ls with
  | nil => exact ⟨hz,ht⟩
  | cons l ls ih =>
    let a := Work.T06.act V ls z
    have e : residue 2 (by decide) (c₁ V 8 l a.2.1) =
        c₁ V 2 l (residue 2 (by decide) a.2.1) := by
      have h := residue_act 2 (by decide) (V.f ≫ₘ p) (line V.qp (frames l)) 1 a.2.1
      rw [line_first,line_first] at h
      exact h
    change c₁ V 8 l a.1 = 0 ∧
      residue 2 (by decide) (c₁ V 8 l a.2.1 + (c₁ V 8 l ^ 4) a.1) = 0
    rw [show a.1 = 0 from ih.1,map_zero,map_zero,add_zero,e,
      show residue 2 (by decide) a.2.1 = 0 from ih.2,map_zero]
    exact ⟨rfl,rfl⟩

omit [IsIntegral P] in
include e in
/-- 順像を中間の底で分けてから装飾を底の作用に移す。 -/
theorem send_pulled_lines (D : ChernData p) (desc : DivisorCriterion g)
    (ls : List (Line W.Y)) (z : Carrier Y.Y) :
    send D Y (Work.T06.act Y (ls.map (Line.pull g)) z) =
      send D W (Work.T06.act W ls (Work.T06.lift (properPush g desc 8) z)) := by
  rw [← project_pulled_lines (W:=W) (Y:=Y) g e desc]
  have comp (x : CH Y.Y 8) : properPush Y.f (D.descend Y) 8 x =
      properPush W.f (D.descend W) 8 (properPush g desc 8 x) := by
    have h := DFunLike.congr_fun (properPush_comp g W.f desc (D.descend W) 8) x
    exact Eq.trans (by simp only [e]) h
  exact Prod.ext (comp _) (Prod.ext (comp _) (comp _))

private theorem first_degree_over (M : Models p)
    (q : Y.Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (eq : q = Y.f ≫ₘ p) :
    letI := source_noetherian p Y
    (fundamental (chernData M) Y).2.1 ∈ (inCH q 8 (Y.dim - (3 : ℤ))).range := by
  subst q
  exact (source_degrees M Y).1

theorem first_over_no_point (M : Models p) (desc : DivisorCriterion g)
    (h : ¬ Contributes (overSource (W:=W) (Y:=Y) g e) 3 2) :
    residue 2 (by decide) (properPush g desc 8 (fundamental (chernData M) Y).2.1) = 0 := by
  let U := overSource (W:=W) (Y:=Y) g e
  have := source_noetherian p Y
  have := source_noetherian _ U
  have hd := first_degree_over (Y:=Y) M (U.f ≫ₘ W.f ≫ₘ p)
    (by change g ≫ₘ W.f ≫ₘ p = _; rw [← Category.assoc,e])
  exact push_zero_of_no_point U desc 3 2 (by decide) h _ hd

omit [CharZero k] [IsIntegral P] in
private theorem top_zero (V : Source p) (desc : DivisorCriterion V.f) (hg : 0 < gap V) :
    properPush V.f desc 8 (prime 8 (genericPoint V.Y)) = 0 := by
  have hz : residueDegree V.f (genericPoint V.Y) = 0 := by
    by_contra hn
    have h : Order.height V.image = Order.height (genericPoint V.Y) :=
      ResidueHeight.height_image p V.f _ hn
    rw [gap,Source.dim,h,sub_self] at hg
    exact lt_irrefl _ hg
  refine (properPush_single V.f desc 8 (genericPoint V.Y)).trans ?_
  rw [hz,Nat.cast_zero,zero_zsmul]

include e in
/-- 中間の底で基本類と一次項を消せば、直線束列の作用の後にも消える。 -/
theorem parity_act_of_push (D : ChernData p) (desc : DivisorCriterion g)
    (ls : List (Line W.Y)) (d : ℤ)
    (hz : properPush g desc 8 (prime 8 (genericPoint Y.Y)) = 0)
    (ht : residue 2 (by decide) (properPush g desc 8 (fundamental D Y).2.1) = 0) :
    residue 2 (by decide) ((raw D Y).act d (ls.map (Line.pull g))).2.1 = 0 := by
  let z := Work.T06.lift (properPush g desc 8) (fundamental D Y)
  rw [act_eq]
  split
  · rw [send_pulled_lines (W:=W) (Y:=Y) g e D desc]
    change residue 2 (by decide)
      (properPush W.f (D.descend W) 8 (Work.T06.act W ls z).2.1) = 0
    rw [residue_push,(act_parity W ls z hz ht).2,map_zero]
  · exact map_zero _

variable [QuasiCompact p] [CompactSpace P]

/-- 法 2 の寄与がなければ、任意の長さの引き戻した直線束列について消える。 -/
theorem parity_pulled_lines (ls : List (Line W.Y)) (d : ℤ)
    (hg : 0 < gap (overSource (W:=W) (Y:=Y) g e))
    (h : ¬ Contributes (overSource (W:=W) (Y:=Y) g e) 3 2) :
    residue 2 (by decide)
      (integral (A6.charts (p:=p)) d ⟨Y,ls.map (Line.pull g)⟩).2.1 = 0 := by
  let U := overSource (W:=W) (Y:=Y) g e
  let desc : DivisorCriterion g := Work.T03.descend _ U
  have hz : properPush g desc 8 (prime 8 (genericPoint Y.Y)) = 0 := top_zero U desc hg
  exact parity_act_of_push (W:=W) (Y:=Y) g e (chernData (Cotangent.models p)) desc ls d hz
    (first_over_no_point (W:=W) (Y:=Y) g e (Cotangent.models p) desc h)

/-- 相対次元差が 4 以上なら、底の直線束列にも剰余体次数にも条件を課さない。 -/
theorem parity_pulled_large (ls : List (Line W.Y)) (d : ℤ)
    (hg : 3 < gap (overSource (W:=W) (Y:=Y) g e)) :
    residue 2 (by decide)
      (integral (A6.charts (p:=p)) d ⟨Y,ls.map (Line.pull g)⟩).2.1 = 0 :=
  parity_pulled_lines (W:=W) (Y:=Y) g e ls d (by omega)
    (fun h => (not_le_of_gt hg) h.gap_le)

namespace ParityPencil

/-- 変形の途中で自由に除ける例外項。中間の底は項ごとに選んでよい。 -/
inductive Pulled : Decorated p → Prop
  | lines {V Z : Source p} (f : Z.Y ⟶ V.Y) [IsProper f] (hf : f ≫ₘ V.f = Z.f)
      (ls : List (Line V.Y))
      (hg : 0 < gap (overSource (W:=V) (Y:=Z) f hf))
      (h : ¬ Contributes (overSource (W:=V) (Y:=Z) f hf) 3 2) :
      Pulled ⟨Z,ls.map (Line.pull f)⟩

/-- 一つの源で変形表示から次数比較を得る。 -/
theorem mod_two_at_presentation (r : Resolution p) (d : ℤ) {S : Set (Decorated p)}
    (bundle : ∀ w ∈ S, residue 2 (by decide) (integral (A6.charts (p:=p)) d w).2.1 = 0)
    {V : Source p} (hv : Corrected.codim V = d) (present : Presented r (S ∪ {w | Pulled w}) V) :
    residue 2 (by decide) (canonical p V).1 =
      V.degree • residue 2 (by decide) (canonical p (r.model V.image)).1 := by
  have proj : ∀ w ∈ S ∪ {w | Pulled w}, value (read (p:=p) d) w = 0 := by
    intro w hw
    rw [read_word]
    rcases hw with hs | hp
    · exact bundle w hs
    change Pulled w at hp
    cases hp with
    | @lines A Z f _ hf ls h₁ h₂ =>
      exact parity_pulled_lines (W:=A) (Y:=Z) f hf ls d h₁ h₂
  have a := compare _ proj present
  rw [read_bare d V hv] at a
  by_cases hz : V.degree = 0
  · rw [hz,zero_zsmul] at a ⊢
    exact a
  rw [read_bare d _ ((codim_model r V.image).trans ((pointCodim_image V hz).trans hv))] at a
  exact a

/-- 点の判定で残った始域にだけ変形列を使う。
    変形中の Pulled の項については、別に消滅を証明する必要はない。 -/
theorem mod_two_of_points (r : Resolution p) (d : ℤ) {S : Set (Decorated p)}
    (bundle : ∀ w ∈ S, residue 2 (by decide) (integral (A6.charts (p:=p)) d w).2.1 = 0)
    (small : ∀ W : Source p, Corrected.codim W = d → gap W ≤ 3 →
      (¬ 2 ∣ W.degree ∨ Contributes W 3 2) → Presented r (S ∪ {w | Pulled w}) W) :
    ModTwo (canonical p) r d := by
  apply (modTwo_iff_points (Cotangent.models p) r d).mpr
  intro V hv hg hc
  exact mod_two_at_presentation r d bundle hv (small V hv hg hc)

end ParityPencil

#print axioms parity_pulled_large
#print axioms ParityPencil.mod_two_of_points

end H4.Stacks433.B
end
