import H4Work06ToddNaturality

/-! # 仮想接束を同じ基底に引き戻して比較する -/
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

variable [Infinite k] (N : ∀ W : Source p, ProjectionNorm (W.f ≫ p))

def pulledChern (h : Line A.Y) (d : ℕ) :=
  Todd.virtual (fun _ => 0) (fun j => moved g e A N h (d+j))

variable [IsIntegral P] (M : Models p)

def pulledCap :=
  Todd.virtual
    (pulledChern g e (M W).1.space N (M W).1.hyperplane W.dim)
    (pulledChern g e (M W).2.space N (M W).2.hyperplane
      (Order.height (genericPoint P)).toNat)

variable [LocallyOfFiniteType p]

theorem cap_push (desc : DivisorCriterion g) (i : ℕ) (z : CH Y.Y 8) :
    properPush g desc 8 (pulledCap g e N M i z) =
      cap M N W i (properPush g desc 8 z) := by
  unfold pulledCap cap tangentData
  refine Todd.virtual_natural _ _ _ _ _ ?_ ?_ i z
  · intro j x
    exact Todd.virtual_natural (properPush g desc 8) (fun _ => 0) _ (fun _ => 0) _
      (fun _ _ => map_zero _) (fun _ => moved_push g e _ N _ _ desc) j x
  · intro j x
    exact Todd.virtual_natural (properPush g desc 8) (fun _ => 0) _ (fun _ => 0) _
      (fun _ _ => map_zero _) (fun _ => moved_push g e _ N _ _ desc) j x

theorem cap_pull [Smooth g] [GeometricallyIntegral g] (i : ℕ) (z : CH W.Y 8) :
    letI := source_noetherian p Y
    letI := source_noetherian p W
    flatPull g 8 (cap M N W i z) = pulledCap g e N M i (flatPull g 8 z) := by
  have := source_noetherian p Y
  have := source_noetherian p W
  unfold pulledCap cap tangentData
  refine Todd.virtual_natural _ _ _ _ _ ?_ ?_ i z
  · intro j x
    exact Todd.virtual_natural (flatPull g 8) (fun _ => 0) _ (fun _ => 0) _
      (fun _ _ => map_zero _) (fun _ => moved_pull g e _ N _ _) j x
  · intro j x
    exact Todd.virtual_natural (flatPull g 8) (fun _ => 0) _ (fun _ => 0) _
      (fun _ _ => map_zero _) (fun _ => moved_pull g e _ N _ _) j x

variable {V : Source p} (f : Y.Y ⟶ V.Y) [IsProper f] (a : (f ≫ V.f) = Y.f)
    (B : Source (V.f ≫ p)) [Smooth B.f] [GeometricallyIntegral B.f]

omit [IsIntegral P] [LocallyOfFiniteType p] in
theorem two_pulled (h : Line A.Y) (l : Line B.Y) (d r i j : ℕ) :
    Commute (pulledChern g e A N h d i) (pulledChern f a B N l r j) := by
  have := source_noetherian p Y
  refine central _ _ _ (fun _ => Commute.zero_right _) (fun v => ?_) j
  apply Commute.symm
  refine central _ _ _ (fun _ => Commute.zero_right _) (fun u => ?_) i
  exact (moment_commute (changed g e A) (changed f a B) ((N Y).source _) ((N Y).source _)
    (h.pull (pullback.snd g A.f)) (l.pull (pullback.snd f B.f)) (d+u) (r+v)
      (over_norm N Y _) (over_norm N Y _)).symm

omit [LocallyOfFiniteType p] in
theorem pulled_commute (i j : ℕ) :
    Commute (pulledCap g e N M i) (pulledCap f a N M j) := by
  unfold pulledCap
  refine central _ _ _ (fun u => ?_) (fun u => ?_) j
  · apply Commute.symm
    refine central _ _ _ (fun v => ?_) (fun v => ?_) i
    · exact two_pulled f a _ N g e _ _ _ _ _ _ _
    · exact two_pulled f a _ N g e _ _ _ _ _ _ _
  · apply Commute.symm
    refine central _ _ _ (fun v => ?_) (fun v => ?_) i
    · exact two_pulled f a _ N g e _ _ _ _ _ _ _
    · exact two_pulled f a _ N g e _ _ _ _ _ _ _

/-- 通常の完全列に対する Whitney 等式。閉順像への射影公式は不要。 -/
def CutWhitney : Prop :=
  ∀ {W : Source p} {l : Line W.Y} (c : Component p W), Normal l c →
    letI := c.closed
    ∀ n, 1 ≤ n → n ≤ 6 →
      pulledCap (W:=W) (Y:=c.D) c.i c.overBase N M n =
        addLine (cap M N c.D) (c₁ c.D 8 (l.pull c.i)) n

theorem normal_whitney (h : CutWhitney N M) : NormalWhitney M N := by
  intro W l c hc n hn ht z
  have := c.closed
  have eq := cap_push (Y:=c.D) (W:=W) c.i c.overBase N M (divisorCriterion_closed _) n z
  rw [h c hc n hn ht,properPush_eq_closedPush] at eq
  exact eq

#print axioms cap_push
#print axioms cap_pull
#print axioms pulled_commute
end H4.Work.T06
end
