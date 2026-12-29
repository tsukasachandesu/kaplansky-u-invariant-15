import H4Work06ToddAction

/-! # 補正直線束の作用を三成分に展開する -/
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

def H {X : Scheme.{0}} (b : AddMonoid.End (CH X 8)) : AddMonoid.End (Carrier X) :=
  AddMonoidHom.mk' (fun z =>
    (b z.1,b z.2.1 + (b^4) z.1,b z.2.2 + (b^4) z.2.1 + (4 : ℕ) • (b^7) z.1))
    (by
      intro x y
      simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
      exact Prod.ext rfl (Prod.ext (by dsimp; abel) (by dsimp; abel)))

variable [Infinite k]

private theorem pow_step (l : Line W.Y) (n : ℕ) (z : Graded W.Y) (d : ℤ) :
    (C W l ^ n).val z d = lift (c₁ W 8 l ^ n) (z (d-n)) := by
  induction n generalizing d with
  | zero => rw [Nat.cast_zero,sub_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change lift (c₁ W 8 l) ((C W l ^ n).val z (d-1)) = _
    rw [ih,show d-1-n = d-↑(n+1 : ℕ) by omega]
    rfl

theorem eval_first (l : Line W.Y) (z : Graded W.Y) (d : ℤ) :
    (f 4 (U W) (C W l)).val z d = H (c₁ W 8 l) (z (d-1)) := by
  rw [fourth_coordinate,mul_assoc (4 : ops W),
    show (4 : ops W) = (4 : ℕ) • (1 : ops W) by simp,smul_mul_assoc,one_mul]
  change lift (c₁ W 8 l) (z (d-1)) +
    (0,((C W l ^ 4).val z (d+3)).1,((C W l ^ 4).val z (d+3)).2.1) +
    (4 : ℕ) • ((0,0,((C W l ^ 7).val z (d+3+3)).1) : Carrier W.Y) = _
  rw [pow_step,pow_step,show d+3-↑(4 : ℕ) = d-1 by omega,
    show d+3+3-↑(7 : ℕ) = d-1 by omega]
  simp only [lift_apply,Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero]
  rfl

def word (W : Source p) (ls : List (Line W.Y)) : ops W :=
  (ls.map fun l => f 4 (U W) (C W l)).prod

def act (W : Source p) (ls : List (Line W.Y)) : AddMonoid.End (Carrier W.Y) :=
  (ls.map fun l => H (c₁ W 8 l)).prod

theorem eval_word (W : Source p) (ls : List (Line W.Y)) (z : Graded W.Y) (d : ℤ) :
    (word W ls).val z d = act W ls (z (d - ls.length)) := by
  induction ls generalizing d with
  | nil => rw [List.length_nil,Nat.cast_zero,sub_zero]; rfl
  | cons a ls ih =>
    change (f 4 (U W) (C W a)).val ((word W ls).val z) d =
      H (c₁ W 8 a) (act W ls (z (d - (a :: ls).length)))
    rw [eval_first,ih,List.length_cons,show d-1-ls.length = d-↑(ls.length+1 : ℕ) by omega]

variable [IsIntegral P] [LocallyOfFiniteType p] (D : ChernData p)

theorem act_eq (W : Source p) (ls : List (Line W.Y)) (d : ℤ) :
    (raw D W).act d ls =
      if codim W + ls.length = d then send D W (act W ls (fundamental D W)) else 0 := by
  change send D W ((word W ls).val (start D W) d) = _
  simp only [eval_word,start,eq_sub_iff_add_eq]
  split <;> simp

#print axioms eval_first
#print axioms act_eq
end H4.Work.T06
end
