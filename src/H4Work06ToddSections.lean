import H4Work06ToddEvaluate
import H4Work06ToddWhitney
import H4Work06ToddDivisor

/-!
# 補正切断公式と補正単項式の閉性

因子自身の補正は一般の固有順像・高次 Chern 作用に依存しない。
一般の滑らかな始域に対しては、通常の Whitney 公式に帰着する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open H4.LM (source_noetherian)
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {W : Source p} {l : Line W.Y} {ds : Pieces p W}

open H4.LM H4.LM.Truncated H4.LM.Corrected
open _root_.Kaplansky.Twist

open scoped IsMulCommutative

def into (c : Component p W) : Carrier c.D.Y →+ Carrier W.Y :=
  letI := c.closed
  lift (closedPush c.i 8)

theorem H_project {X Y : Scheme.{0}} (r : CH X 8 →+ CH Y 8)
    (a : AddMonoid.End (CH X 8)) (b : AddMonoid.End (CH Y 8))
    (h : ∀ z, r (a z) = b (r z)) (z : Carrier X) :
    lift r (H a z) = H b (lift r z) := by
  have pow (n : ℕ) (v) : r ((a^n) v) = (b^n) (r v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact (h _).trans (congrArg b ih)
  change (r (a z.1),r (a z.2.1 + (a^4) z.1),
    r (a z.2.2 + (a^4) z.2.1 + (4 : ℕ) • (a^7) z.1)) = _
  rw [map_add,map_add,map_add,map_nsmul,h,h,h,pow,pow,pow]
  rfl

variable [Infinite k]

theorem act_project (c : Component p W) (ls : List (Line W.Y)) (z : Carrier c.D.Y) :
    into c (act c.D (ls.map (Line.pull c.i)) z) = act W ls (into c z) := by
  have := c.closed
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    exact (H_project (closedPush c.i 8) _ _ (project 8 c a) _).trans
      (congrArg (H (c₁ W 8 a)) ih)

theorem act_swap (l : Line W.Y) (ls : List (Line W.Y)) (z : Carrier W.Y) :
    act W (l :: ls) z = act W ls (H (c₁ W 8 l) z) := by
  have e : word W (l::ls) = word W ls * f 4 (U W) (C W l) := mul_comm _ _
  have h := eval_word W (l::ls) (fun _ => z) 0
  rw [e] at h
  change (word W ls).val ((f 4 (U W) (C W l)).val (fun _ => z)) 0 = act W (l :: ls) z at h
  rw [eval_word,eval_first] at h
  exact h.symm

private def thetaLine {X : Scheme.{0}} (b : AddMonoid.End (CH X 8)) : CH X 8 →+ Carrier X :=
  AddMonoidHom.mk' (fun z => (z,(b^3) z,(4 : ℕ) • (b^6) z)) (by
    intro x y
    simp only [map_add,Prod.mk_add_mk]
    exact Prod.ext rfl (Prod.ext rfl (smul_add (4 : ℕ) ((b^6) x) ((b^6) y))))

/-- 含意の入力は LM の切断そのもの。実際の補正順像を全成分について足す。 -/
theorem corrected_divisor (h : Cut p W l ds) :
    ∃ cs : List (Component p W), ds = cs.map (fun c => ⟨c.D,Line.pull c.i⟩) ∧
      (∀ c ∈ cs, Normal l c) ∧
      H (c₁ W 8 l) (prime 8 (genericPoint W.Y),0,0) = (cs.map (divisorPush l)).sum := by
  obtain ⟨cs,rfl,e,n⟩ := smooth_cut 8 h
  refine ⟨cs,rfl,n,?_⟩
  let b := c₁ W 8 l
  let z := prime 8 (genericPoint W.Y)
  have val : H b (z,0,0) = thetaLine b (b z) := by
    change (b z,b 0 + (b^4) z,b 0 + (b^4) 0 + (4 : ℕ) • (b^7) z) = _
    rw [map_zero,map_zero,zero_add,zero_add,zero_add]
    rfl
  rw [val,show b z = _ from e,AddMonoidHom.map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  have := c.closed
  rw [divisorPush_eq,proj_pow,proj_pow,
    show closedPush c.i 8 (prime 8 (genericPoint c.D.Y)) = prime 8 (point c) from
      closedPush_single _ _ _ _]
  rfl

variable (D : ChernData p)

omit [Infinite k] in
theorem send_into (c : Component p W) (z : Carrier c.D.Y) :
    send D W (into c z) = send D c.D z := by
  have := c.closed
  have eq (x : CH c.D.Y 8) : properPush W.f (D.descend W) 8 (closedPush c.i 8 x) =
      properPush c.D.f (D.descend c.D) 8 x := by
    rw [← properPush_eq_closedPush]
    have h := DFunLike.congr_fun
      (properPush_comp c.i W.f (divisorCriterion_closed c.i) (D.descend W) 8).symm x
    exact h.trans (by simp only [c.overBase])
  exact Prod.ext (eq _) (Prod.ext (eq _) (eq _))

theorem H_fundamental (hw : Whitney D) (l : Line W.Y) :
    H (c₁ W 8 l) (fundamental D W) =
      twist D W (c₁ W 8 l) (c₁ W 8 l (prime 8 (genericPoint W.Y))) := by
  let z := prime 8 (genericPoint W.Y)
  let b := c₁ W 8 l
  let t := Todd.t (D.cap W)
  let u := Todd.t2 (D.cap W)
  obtain ⟨e,f⟩ := Todd.commute b (D.cap W) (D.cap W)
    (fun n x => DFunLike.congr_fun (hw.2.2.1 W l n).eq x) z
  change (b z,b (t z) + (b^4) z,b (u z) + (b^4) (t z) + (4 : ℕ) • (b^7) z) =
    (b z,t (b z) + (b^3) (b z),u (b z) + (b^3) (t (b z)) + (4 : ℕ) • (b^6) (b z))
  change b (t z) = t (b z) at e
  change b (u z) = u (b z) at f
  rw [← e,← f]
  rfl

variable [IsIntegral P] [LocallyOfFiniteType p]

theorem sections (hw : Whitney D) : Raw.Sections (raw D) := by
  intro d W l ds ls hc
  obtain ⟨cs,rfl,cut,n⟩ := smooth_cut 8 hc
  rw [act_eq,act_swap,H_fundamental D hw,cut,AddMonoidHom.map_list_sum,
    AddMonoidHom.map_list_sum,AddMonoidHom.map_list_sum,List.map_map,List.map_map,
    List.map_map,List.map_map,List.length_cons]
  have grade (c : Component p W) :
      codim c.D + ((ls.map (Line.pull c.i)).length : ℤ) =
        codim W + ((ls.length+1 : ℕ) : ℤ) := by
    rw [List.length_map,Corrected.codim,Corrected.codim]
    have := c.codim
    omega
  split
  · rename_i hd
    apply congrArg List.sum
    apply List.map_congr_left
    intro c h
    have := c.closed
    change send D W (act W ls (twist D W (c₁ W 8 l) (prime 8 (point c)))) =
      (raw D c.D).act d (ls.map (Line.pull c.i))
    rw [act_eq,if_pos ((grade c).trans hd),← send_into D c,act_project]
    rw [← show closedPush c.i 8 (prime 8 (genericPoint c.D.Y)) = prime 8 (point c) from
      closedPush_single _ _ _ _,whitney_push D hw c (n c h)]
    rfl
  · rename_i hd
    symm
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    change (raw D c.D).act d (ls.map (Line.pull c.i)) = 0
    rw [act_eq,if_neg (fun h => hd ((grade c).symm.trans h))]

/-- 補正した単項式の任意の順像を、指定された次数の M に入れる。 -/
theorem closed [CharZero k] (hw : Whitney D) (W : Source p) (ls : List (Line W.Y)) :
    send D W (act W ls (fundamental D W)) ∈ (corrected D.terms).M (codim W + ls.length) := by
  have h := Raw.closed (raw D) (sections D hw) W (codim W + ls.length) ls
  rwa [act_eq,if_pos rfl] at h

#check @corrected_divisor
#print axioms corrected_divisor
#print axioms closed
end H4.Work.T06
end
