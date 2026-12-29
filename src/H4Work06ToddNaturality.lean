import H4Work06ToddCap

/-! # 射影化に沿う超平面作用の、固有順像・平坦引き戻しとの両立 -/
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

open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
variable {Y : Source p} (g : Y.Y ⟶ W.Y) [IsProper g] (e : (g ≫ W.f) = Y.f)
    (A : Source (W.f ≫ p)) [Smooth A.f] [GeometricallyIntegral A.f]

def overSource (e : (g ≫ W.f) = Y.f) : Source (W.f ≫ p) where
  Y := Y.Y
  f := g
  smooth := by rw [← Category.assoc,e]; infer_instance
  compact := by rw [← Category.assoc,e]; infer_instance
  qp := by rw [← Category.assoc,e]; exact Y.qp

def changed (e : (g ≫ W.f) = Y.f) (A : Source (W.f ≫ p)) [Smooth A.f]
    [GeometricallyIntegral A.f] : Source (Y.f ≫ p) where
  Y := pullback g A.f
  f := pullback.fst g A.f
  integral := by have := source_noetherian p Y; infer_instance
  qp := by
    rw [← e,Category.assoc,← Category.assoc,pullback.condition,Category.assoc]
    exact square_qp A (overSource g e)

instance change_smooth : Smooth (changed g e A).f :=
  inferInstanceAs (Smooth (pullback.fst g A.f))

instance change_integral : GeometricallyIntegral (changed g e A).f :=
  inferInstanceAs (GeometricallyIntegral (pullback.fst g A.f))

variable [Infinite k] (N : ∀ W : Source p, ProjectionNorm (W.f ≫ p))
    (h : Line A.Y) (d : ℕ)

def baseMoment :=
  letI := source_noetherian p W
  moment A ((N W).source A) h d

def moved :=
  letI := source_noetherian p Y
  moment (changed g e A) ((N Y).source _) (h.pull (pullback.snd g A.f)) d

theorem moved_push (desc : DivisorCriterion g) (z : CH Y.Y 8) :
    properPush g desc 8 (moved g e A N h d z) =
      baseMoment A N h d (properPush g desc 8 z) := by
  have := source_noetherian p W
  have := source_noetherian p Y
  have := source_noetherian (W.f ≫ p) A
  let C := changed g e A
  let G := square A (overSource g e)
  let i := pullback.snd g A.f
  let r := pullback.fst g A.f
  have : AlgebraicGeometry.IsNoetherian (pullback g A.f) := source_noetherian _ C
  have : AlgebraicGeometry.IsNoetherian C.Y := source_noetherian _ C
  have : AlgebraicGeometry.IsNoetherian G.Y := source_noetherian _ G
  have n : PrincipalNorm i := (over_norm N W A).source G
  let di : DivisorCriterion i := proper_criterion G n.norm n.curve
  let nr := (N Y).source C
  let dr : DivisorCriterion r := proper_criterion C nr.norm nr.curve
  let na := (N W).source A
  let da := proper_criterion A na.norm na.curve
  have eq (v : CH C.Y 8) : properPush g desc 8 (properPush r dr 8 v) =
      properPush A.f da 8 (properPush i di 8 v) := by
    have w : (r ≫ g) = (i ≫ A.f) := pullback.condition
    have j : properPush (r ≫ g) (dr.comp r g desc) 8 =
        properPush (i ≫ A.f) (di.comp i A.f da) 8 := by simp only [w]
    rw [properPush_comp r g dr desc,properPush_comp i A.f di da] at j
    exact DFunLike.congr_fun j v
  have line : c₁ C 8 (h.pull i) = c₁ G 8 (h.pull G.f) := by
    apply ext_prime
    intro x
    exact (T04.first_prime C.qp (frames (h.pull i)) 8 x).trans
      (T04.first_prime G.qp (frames (h.pull G.f)) 8 x).symm
  have proj (t : ℕ) (x : CH C.Y 8) :
      properPush i di 8 ((c₁ C 8 (h.pull i) ^ t) x) =
        (c₁ A 8 h ^ t) (properPush i di 8 x) := by
    rw [line]
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ',pow_succ']
      exact (projection A.qp G n di 8 h _).trans (congrArg (c₁ A 8 h) ih)
  change properPush g desc 8 (properPush r dr 8
      ((c₁ C 8 (h.pull i) ^ d) (flatPull r 8 z))) =
    properPush A.f da 8 ((c₁ A 8 h ^ d) (flatPull A.f 8 (properPush g desc 8 z)))
  rw [eq,proj,base_change (IsPullback.of_hasPullback g A.f) desc di]

theorem moved_pull [Smooth g] [GeometricallyIntegral g] (z : CH W.Y 8) :
    letI := source_noetherian p Y
    letI := source_noetherian p W
    flatPull g 8 (baseMoment A N h d z) = moved g e A N h d (flatPull g 8 z) := by
  have := source_noetherian p W
  have := source_noetherian p Y
  have := source_noetherian _ A
  let C := changed g e A
  let G := square A (overSource g e)
  let i := pullback.snd g A.f
  let r := pullback.fst g A.f
  have : AlgebraicGeometry.IsNoetherian (pullback g A.f) := source_noetherian _ C
  have : AlgebraicGeometry.IsNoetherian C.Y := source_noetherian _ C
  have : AlgebraicGeometry.IsNoetherian G.Y := source_noetherian _ G
  have : Smooth G.f := inferInstanceAs (Smooth i)
  have : GeometricallyIntegral G.f := inferInstanceAs (GeometricallyIntegral i)
  let nr := (N Y).source C
  let dr : DivisorCriterion r := proper_criterion C nr.norm nr.curve
  let na := (N W).source A
  let da := proper_criterion A na.norm na.curve
  have line : c₁ G 8 (h.pull G.f) = c₁ C 8 (h.pull i) := by
    apply ext_prime
    intro x
    exact (T04.first_prime G.qp (frames (h.pull G.f)) 8 x).trans
      (T04.first_prime C.qp (frames (h.pull i)) 8 x).symm
  have pl (t : ℕ) (x : CH A.Y 8) :
      flatPull i 8 ((c₁ A 8 h ^ t) x) = (c₁ C 8 (h.pull i) ^ t) (flatPull i 8 x) := by
    rw [← line]
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ',pow_succ']
      exact (pull_line G A.qp h _).trans (congrArg (c₁ G 8 (h.pull G.f)) ih)
  change flatPull g 8 (properPush A.f da 8 ((c₁ A 8 h ^ d) (flatPull A.f 8 z))) =
    properPush r dr 8 ((c₁ C 8 (h.pull i) ^ d) (flatPull r 8 (flatPull g 8 z)))
  rw [base_change (IsPullback.of_hasPullback g A.f).flip da dr,pl,
    pull_twice r i g A.f pullback.condition]

#print axioms moved_push
#print axioms moved_pull
end H4.Work.T06
end
