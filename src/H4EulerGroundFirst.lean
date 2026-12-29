import H4EulerGroundClasses
import H4EulerSource

/-!
# 分裂先で選んだ整数の半分に対する一次の Euler 式

底からの引き戻しに限らず、射影束上の任意の類に対して、
相対接束の一次補正の順像を四つの通常の順像で計算する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.LM.BaseChange
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground.Split
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 155000

attribute [local instance] noethStage stageIntegral rootsChar

section
variable {G : Type} [AddCommGroup G]

def cubic (r : ℕ) (a : ℕ → AddMonoid.End G) (e : ℕ → G) (j : ℕ) : G :=
  -Todd.t a (e j) - (r+1) • e (j+3) + 3 • a 1 (e (j+2)) +
    3 • a 1 (a 1 (e (j+1))) - 6 • a 2 (e (j+1))

def firstTerm (a : ℕ → AddMonoid.End G) (e : ℕ → G) (i : ℕ) : G :=
  -Todd.t a (e i) + i • e (i+3) + 3 • a 1 (e (i+2)) +
    3 • a 1 (a 1 (e (i+1))) - 6 • a 2 (e (i+1))
end

section
variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian X]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

omit [IsIntegral X] [QuasiCompact p] in
theorem send_series (m : ℤ) (r i : ℕ) (z : CH B.Y m) :
    letI := source_noetherian p B
    sendAt m B (seriesAt m (secondCopy B) (l.pull (other B)) r i z) =
      seriesAt m B l r i (sendAt m B z) := by
  have := source_noetherian p B
  exact moment_change_at m rfl B (secondCopy B) l (Work.T03.descend _ B)
    (across_square B B) (r+i) z

include c in
theorem first_push (M : Models p) (j : ℕ) (z : CH B.Y 8) :
    let h := c₁ B 8 l
    let e := fun n : ℕ => sendAt 8 B ((h ^ n) z)
    sendAt 8 B ((h ^ j) (Todd.t (cap M projections B) z)) = cubic r (EulerGeometry.series B l r) e j := by
  have := source_noetherian p B
  let h := c₁ B 8 l
  let a := EulerGeometry.series B l r
  let b := onSource B B l r
  let u := sendAt 8 B
  let d := cap M projections B
  have hc (i : ℕ) : Commute h (b i) :=
    moment_line_at 8 (secondCopy B) _ B.qp l (r+i)
  have z₀ : b 0 = 1 := DFunLike.ext _ _
    (normalized_at 8 (secondCopy B) _ (across_charts B B l c).fibers).2
  have bb : ∀ i j, Commute (b i) (b j) :=
    series_commute_at 8 (secondCopy B) (secondCopy B) _ _ r r
  have ht : (h ^ j) (Todd.t d z) = Todd.t d ((h ^ j) z) :=
    (Todd.commute _ d d (fun i y =>
      DFunLike.congr_fun ((cap_line M projections B l i).pow_left j).eq y) z).1
  have move (i : ℕ) (y : CH B.Y 8) : u (b i y) = a i (u y) :=
    send_series B l 8 r i y
  have hd : Todd.t d = -Todd.t (twisted r h b) := (source_terms M B l c).1
  have commute (i n : ℕ) (y : CH B.Y 8) :
      (h^n) (b i y) = b i ((h^n) y) := DFunLike.congr_fun ((hc i).pow_left n).eq y
  have step (i : ℕ) (y : CH B.Y 8) : h (b i y) = b i (h y) := commute i 1 y
  have add (n : ℕ) : (h^n) ((h^j) z) = (h^(j+n)) z := by rw [Nat.add_comm,pow_add]; rfl
  have add₁ : h ((h^j) z) = (h^(j+1)) z := add 1
  change u ((h ^ j) (Todd.t d z)) = _
  rw [ht,hd,cubic_apply r h b z₀ hc bb,commute,step,step,step,add,add,add₁]
  rw [map_sub,map_add,map_add,map_sub,map_neg,map_nsmul,map_nsmul,map_nsmul,map_nsmul,
    (Todd.commute u b a move _).1,move,move,move,move]
  rfl

#print axioms send_series
#print axioms first_push
end

section
variable {G K : Type} [AddCommGroup G] [AddCommGroup K]

theorem first_move (s : G →+ K) (a : ℕ → AddMonoid.End G) (b : ℕ → AddMonoid.End K)
    (move : ∀ i x, s (a i x) = b i (s x)) (e : ℕ → G) (i : ℕ) :
    s (firstTerm a e i) = firstTerm b (fun j => s (e j)) i := by
  simp only [firstTerm,map_neg,map_add,map_sub,map_nsmul,move,(Todd.commute s a b move _).1]

theorem first_shift (a : ℕ → AddMonoid.End G) (e : ℕ → G) (j : ℕ) :
    cubic 5 a (fun n => e (n+2)) j + 8 • e (j+3+2) + j • e (j+3+2) =
      firstTerm a e (j+2) := by
  rw [cubic,firstTerm,add_smul j 2]
  change -Todd.t a (e (j+2)) - 6 • e (j+5) + 3 • a 1 (e (j+4)) +
    3 • a 1 (a 1 (e (j+3))) - 6 • a 2 (e (j+3)) + 8 • e (j+5) + j • e (j+5) =
    -Todd.t a (e (j+2)) + (j • e (j+5) + 2 • e (j+5)) + 3 • a 1 (e (j+4)) +
    3 • a 1 (a 1 (e (j+3))) - 6 • a 2 (e (j+3))
  abel
end

variable {F : Type} [Field F] (f : K₀ →+* F)

def q₈ : ℕ → AddMonoid.End (CH (model f) 8) :=
  letI := charZero_stage f
  EulerGeometry.series (bundle f) (hyperplane f) 5

theorem q₈_reduce (i : ℕ) (x : CH (model f) 0) :
    reduce 8 (Q f i x) = q₈ f i (reduce 8 x) := by
  have := charZero_stage f
  rw [quotient_action,A3.act_reduce,segre_action _ _ _ (atlas f)]
  rfl

theorem first_plane_on {Y X : Scheme.{0}} (u : CH Y 8 →+ CH X 8)
    (h : AddMonoid.End (CH Y 8)) (y : Carrier Y) (a : ℕ → AddMonoid.End (CH X 8))
    (e : ℕ → CH X 8) (j : ℕ)
    (p : ∀ n : ℕ, u ((h^n) y.1) = e (n+2))
    (t : u ((h^j) y.2.1) = cubic 5 a (fun n => e (n+2)) j) :
    u ((H h ^ j) (normal h 8 y)).2.1 = firstTerm a e (j+2) := by
  have k : (h^j) ((h^3) y.1) = (h^(j+3)) y.1 := by rw [pow_add]; rfl
  rw [Cuts.cut_power]
  change u ((h^j) (y.2.1 + 8 • (h^3) y.1) + j • (h^(j+3)) y.1) = _
  rw [map_add,map_add,map_add,map_nsmul,map_nsmul,map_nsmul,k,t,p]
  exact first_shift a e j

theorem corrected_linear {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [Smooth p] (B : Source p) (x : CH B.Y 0) :
    (correctedClass B x).2.1 = Todd.t (cap (Cotangent.models p) projections B) (reduce 8 x) :=
  zero_add (Todd.t (cap (Cotangent.models p) projections B) (reduce 8 x))

theorem plane_first (w : Halves f) (j : ℕ) :
    (planeValue f w.y j).2.1 =
      firstTerm (q₈ f) (fun i => reduce 8 (ordinary f w i)) (j+2) := by
  have := charZero_stage f
  have p (n : ℕ) : sendAt 8 (bundle f) ((h₈ f ^ n) w.y.1) = reduce 8 (ordinary f w (n+2)) := by
    have t := head_reduced f w.head (n+2) (by omega)
    rw [plane_head _ _ _ (by omega),Nat.add_sub_cancel] at t
    exact t
  refine first_plane_on (sendAt 8 (bundle f)) (h₈ f) w.y (q₈ f)
    (fun i => reduce 8 (ordinary f w i)) j p ?_
  have b : w.y.2.1 = Todd.t (cap (Cotangent.models (Family.proj f)) projections (bundle f))
      (reduce 8 w.b) := corrected_linear (bundle f) w.b
  rw [b,← funext p]
  exact first_push (bundle f) (hyperplane f) (atlas f)
    (Cotangent.models (Family.proj f)) j (reduce 8 w.b)

theorem value_first (w : Halves f) (i : ℕ) (hi : 2 ≤ i) :
    (value f w i).2.1 = reduce 8 (firstTerm (Ground.action f) (ordinary f w) i) := by
  rw [value,E,if_pos hi,plane_first,Nat.sub_add_cancel hi]
  exact (first_move (reduce 8) (Ground.action f) (q₈ f) (q₈_reduce f) _ _).symm

#print axioms first_move
#print axioms plane_first
#print axioms value_first

/-- Cᵢ の一次項を整数で二等分した値。vEᵢ₊₃ が最後の引き算に当たる。 -/
def halfFirst (w : Halves f) (i : ℕ) :=
  firstTerm (Ground.action f) (ordinary f w) i - ordinary f w (i+3)

theorem cut_first (w : Halves f) (i : ℕ) (hi : 2 ≤ i) :
    (sectionOp f (5+i) (unitClass f)).2.1 = (2 : ℤ) • reduce 8 (halfFirst f w i) := by
  rw [formula f w i hi]
  change (2 : ℤ) • (value f w i).2.1 + (-2 : ℤ) • (value f w (i+3)).1 = _
  rw [value_first f w i hi,(coefficients f w (i+3) (by omega)).2.2.1,
    halfFirst,map_sub]
  abel

theorem split_first_term (i : ℕ) (hi : 2 ≤ i) :
    (splitValue f i).2.1 = reduce 8 (firstTerm (splitQ f) (splitClass f) i) :=
  value_first _ (finiteHalves f) i hi

theorem closed_first_term [IsAlgClosed F] (i : ℕ) (hi : 2 ≤ i) :
    (value f (closedHalves f) i).2.1 =
      reduce 8 (firstTerm (Ground.action f) (ordinary f (closedHalves f)) i) :=
  value_first f (closedHalves f) i hi

#print axioms cut_first
#print axioms split_first_term
#print axioms closed_first_term

end H4.Stacks433.Two.Ground.Split
end
