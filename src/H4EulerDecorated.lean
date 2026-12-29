import H4EulerOperators
import H4A3Euler

/-!
# 既に切断した源に対する射影束の作用

補正基本類と超平面作用を交換してから基底変換し、積公式を使って
ファイバー積の基本類に戻す。各回の切断を記録する塔と作用素の積をつなぐ。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
variable {X : Scheme.{0}}

theorem tau_hyper (a : ℕ → AddMonoid.End (CH X 8)) (b : AddMonoid.End (CH X 8))
    (h : ∀ i, Commute b (a i)) (z : Carrier X) : tau a (H b z) = H b (tau a z) := by
  have split (y : Carrier X) :
      H b y = Work.T06.lift b y + timesT (Work.T06.lift (b^4) y) +
        (4 : ℕ) • timesT (timesT (Work.T06.lift (b^7) y)) := by
    simp [H,Work.T06.lift_apply,timesT]
    rfl
  have move (n : ℕ) (y : Carrier X) :
      tau a (Work.T06.lift (b^n) y) = Work.T06.lift (b^n) (tau a y) :=
    (tau_move _ _ _ (fun i x => DFunLike.congr_fun ((h i).pow_left n).eq x) y).symm
  rw [split,split,map_add,map_add,map_nsmul,tau_t,tau_t,tau_t,move,move]
  rw [← tau_move b a a (fun i x => DFunLike.congr_fun (h i).eq x)]

end

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]
    (W : Source p)

omit [AlgebraicGeometry.IsNoetherian P] in
theorem tau_lines (M : Models p) (ls : List (Line W.Y)) (z : Carrier W.Y) :
    let D := chernData M
    tau (D.cap W) (Work.T06.act W ls z) = Work.T06.act W ls (tau (D.cap W) z) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    exact (tau_hyper _ (c₁ W 8 l) (cap_line M projections W l) _).trans
      (congrArg (H (c₁ W 8 l)) ih)

omit [IsIntegral P] [AlgebraicGeometry.IsNoetherian P] in
theorem pull_lines (ls : List (Line W.Y)) (z : Carrier W.Y) :
    Work.T06.lift (pullW B W 8) (Work.T06.act W ls z) =
      Work.T06.act (totalSpace B W) (ls.map (Line.pull (pullback.fst W.f B.f)))
        (Work.T06.lift (pullW B W 8) z) := by
  let Y := totalSpace B W
  let f : Y.Y ⟶ W.Y := pullback.fst W.f B.f
  have := source_noetherian p W
  have : IsProper f := inferInstanceAs (IsProper (pullback.fst W.f B.f))
  let V := overSource (W:=W) (Y:=Y) f pullback.condition
  have : Smooth V.f := inferInstanceAs (Smooth (pullback.fst W.f B.f))
  have : GeometricallyIntegral V.f := inferInstanceAs (GeometricallyIntegral (pullback.fst W.f B.f))
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have e (y : CH W.Y 8) :
        pullW B W 8 (c₁ W 8 l y) = c₁ Y 8 (l.pull f) (pullW B W 8 y) :=
      H4.Stacks433.Euler.pull_first W.qp V l 8 y
    exact (H_project (pullW B W 8) _ _ e _).trans (congrArg (H (c₁ Y 8 (l.pull f))) ih)

theorem decorated_transfer (M : Models p) (n : PrincipalNorm (Work.T06.square B W).f)
    (rel : Relative B (chernData M) W n) (ls : List (Line W.Y)) :
    let D := chernData M
    let Y := totalSpace B W
    let f : Y.Y ⟶ W.Y := pullback.fst W.f B.f
    tau (D.cap B) (Work.T06.lift (pullB B 8) (Work.T06.send D W
      (Work.T06.act W ls (fundamental D W)))) =
      transfer B W n (Work.T06.act Y (ls.map (Line.pull f)) (fundamental D Y)) := by
  obtain ⟨u,v,hu,hv,uu,uv,vv,wh,up,down⟩ := rel
  let D := chernData M
  let Y := totalSpace B W
  let g := (Work.T06.square B W).f
  let r : CH Y.Y 8 →+ CH B.Y 8 := properPush g (descent B W n) 8
  have h : Work.T06.lift (pullW B W 8) (constTerm W.Y (prime 8 (genericPoint W.Y))) =
      constTerm Y.Y (prime 8 (genericPoint Y.Y)) := by
    change (pullW B W 8 (prime 8 (genericPoint W.Y)),pullW B W 8 0,pullW B W 8 0) = _
    rw [pullW_top,map_zero]
    rfl
  dsimp only
  rw [pullB_send B W D (descent B W n)]
  change tau (D.cap B) (Work.T06.lift r (Work.T06.lift (pullW B W 8)
    (Work.T06.act W ls (fundamental D W)))) = _
  rw [← tau_move r u _ up,← tau_one D W,← tau_lines W M ls,tau_move _ _ _ down,
    tau_mul u v hu hv uu uv vv,← tau_congr _ _ wh,pull_lines,h,tau_lines _ M,tau_one]
  rfl

/-- 以前の切断を引き戻し、新たな n 個の超平面をその前に加える。 -/
theorem cuts_decorated (l : Line B.Y) {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)
    (M : Models p) (ls : List (Line W.Y)) (n : ℕ) :
    let D := chernData M
    let Y := totalSpace B W
    let f : Y.Y ⟶ W.Y := pullback.fst W.f B.f
    let g : Y.Y ⟶ B.Y := (Work.T06.square B W).f
    cuts B l D n (Work.T06.send D W (Work.T06.act W ls (fundamental D W))) =
      Work.T06.send D Y (Work.T06.act Y
        (List.replicate n (l.pull g) ++ ls.map (Line.pull f))
        (fundamental D Y)) := by
  have rel := projective_relative M B W l c
  dsimp only
  rw [cuts,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    decorated_transfer B W M _ rel,transfer_H,transfer_send]
  simp only [Work.T06.act,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate]
  rfl

#print axioms tau_hyper
#print axioms pull_lines
#print axioms cuts_decorated
end H4.Stacks433.EulerGeometry
