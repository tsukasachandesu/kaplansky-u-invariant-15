import H4EulerCapFamily
import H4EulerSectionClass

/-!
# 全次数の相対 Euler 式

余接束の二つの射影化で得る次数別の仮想接束を全次数で比較する。
対角切断の類から、相対次元を超える Chern 作用の消滅も同時に従う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.T06
open H4.Generic.Cycles.Diagonal
open H4.Work.FlagProbe
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Projective
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
open PowerSeries
variable {R : Type} [Ring R]

theorem chern_series (a : ℕ → R) :
    PowerSeries.mk (chern a) = (PowerSeries.mk a).invOfUnit 1 := by
  ext1 n
  rw [coeff_mk]
  rfl

theorem chern_cancel (t s : ℕ → R) (ht : t 0 = 1) (hs : s 0 = 1) :
    PowerSeries.mk (chern (whitneySum t s)) * PowerSeries.mk t = PowerSeries.mk (chern s) := by
  have h : whitneySum t s 0 = 1 := by simp [whitneySum,ht,hs]
  apply left_inv_eq_right_inv (a := PowerSeries.mk s)
  · rw [mul_assoc,← mk_whitney,chern_series]
    exact invOfUnit_mul _ _ (constant _ h)
  rw [chern_series]
  exact mul_invOfUnit _ _ (constant _ hs)

theorem chern_head (a : ℕ → R) (h : a 0 = 1) {n : ℕ} (hn : n ≤ 6) :
    Todd.virtual (fun _ => 0) a n = chern a n := by
  have z : Todd.totalSix (fun _ => (0 : R)) = 1 := by
    ext1 i
    simp only [Todd.totalSix,coeff_mk,coeff_one,ite_self]
  rw [Todd.virtual,Todd.virtualSeries,z,one_mul,chern]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_invOfUnit,coeff_invOfUnit]
    split
    · rfl
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨i,j⟩ eq
    have ij : i+j = n := by simpa using eq
    change (if j < n then (coeff i (Todd.totalSix a)) *
        (coeff j ((Todd.totalSix a).invOfUnit 1)) else 0) = _
    split
    · rename_i lt
      rw [ih j lt (by omega)]
      have e : coeff i (Todd.totalSix a) = coeff i (PowerSeries.mk a) := by
        rw [Todd.totalSix,coeff_mk,coeff_mk,if_pos (show i ≤ 6 by omega)]
        split
        · subst i
          exact h.symm
        · rfl
      rw [e]
    · rfl
end

section
open A3 Cotangent PowerSeries
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X]
    {q : Y ⟶ Spec (.of k)} [Smooth q] [IsIntegral Y]
    {t : Z ⟶ Spec (.of k)} [Smooth t] [IsIntegral Z]
    {i : X ⟶ Y} {j : X ⟶ Z}
    (D : Projectivization q p i) (T : Projectivization t p j)

/-- 二つの余接束の射影化の商を、打ち切らない次数別作用で表す。 -/
def relative : A3.Series p :=
  classes D.space D.hyperplane (Order.height (genericPoint Y)).toNat *
    A4.segreSeries T.space T.hyperplane (Order.height (genericPoint Z)).toNat

theorem relative_series (m : ℤ) :
    PS p m (relative D T) =
      PowerSeries.mk (chern (segAt m D)) * PowerSeries.mk (segAt m T) := by
  rw [relative,ps_mul,class_series D.space D.hyperplane ((covered q).charts D),
    PS,segre T.space T.hyperplane ((covered t).charts T)]

theorem relative_quotient (m : ℤ) (s : ℕ → AddMonoid.End (CH X m))
    (hs : s 0 = 1) (e : segAt m D = whitneySum (segAt m T) s) :
    act p m (relative D T) = chern s := by
  have h := relative_series D T m
  rw [e,chern_cancel _ _ (seg_zero_at m T) hs] at h
  funext n
  have w := congrArg (coeff n) h
  rw [PS,coeff_mk,coeff_mk] at w
  exact w
end

section
open Cotangent A3 PowerSeries
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (B W : Source p)
    (g : W.Y ⟶ B.Y) (e : (g ≫ₘ B.f) = W.f) (l : Line B.Y) {r : ℕ}
    (c : Fiber.Charts p B.f (frames l) r) (m : ℤ)

section
variable [Smooth B.f] [GeometricallyIntegral B.f]

/-- 相対射影束上の点 g を、W 上での切断にする。 -/
abbrev graph : W.Y ⟶ (crossed B W).Y :=
  (across_square B W).lift g (𝟙 _) (by rw [e,Category.id_comp])

omit [CharZero k] [IsIntegral P] [Smooth p] in
theorem over_graph : graph B W g e ≫ₘ (crossed B W).f = 𝟙 _ :=
  IsPullback.lift_snd _ _ _ _

omit [CharZero k] [IsIntegral P] [Smooth p] in
theorem along_graph : graph B W g e ≫ₘ across B W = g :=
  IsPullback.lift_fst _ _ _ _

abbrev graphLine := difference (l.pull (across B W)) ((l.pull g).pull (crossed B W).f)

omit [IsIntegral P] in
include c e in
theorem graph_series :
    letI := source_noetherian p W
    letI := proper_over B W g e
    seriesAt m (crossed B W) (graphLine B W g l) r = alongSeries m B W g l r := by
  have := source_noetherian p W
  have := proper_over B W g e
  exact funext (twist_at m (crossed B W) W.qp (l.pull (across B W)) (l.pull g)
    (across_charts B W l c).fibers)

end

/-- B の相対接束を W に引き戻した仮想接束。 -/
def fullAlong : A3.Series (W.f ≫ₘ p) :=
  letI := source_noetherian p W
  relative (projectivize (B.f ≫ₘ p) (W.f ≫ₘ p) g W.qp) ((Cotangent.models p) W).2

include e c

omit [IsIntegral P] in
/-- 任意の W → B に沿うグラフの類と逆 Segre 級数の階数上限。 -/
theorem graph_class :
    letI := source_noetherian p W
    letI := c.smooth
    letI := c.integral
    letI := proper_over B W g e
    let C := crossed B W
    let H := graphLine B W g l
    let s := graph B W g e
    letI := section_closed C.f s (over_graph B W g e)
    let a := alongSeries m B W g l r
    (∀ x : CH W.Y m, equation (pullB C m) (c₁ C m H) a r x = closedPush s m x) ∧
      ∀ n : ℕ, r < n → chern a n = 0 := by
  have := source_noetherian p W
  have := c.smooth
  have := c.integral
  have := proper_over B W g e
  have h := section_formula (crossed B W) (l.pull (across B W)) (across_charts B W l c)
    m W.qp (graph B W g e) (over_graph B W g e)
  have line : (l.pull (across B W)).pull (graph B W g e) = l.pull g := by
    rw [← Line.pull_comp,along_graph]
  rw [line] at h
  rw [← graph_series B W g e l c m]
  exact h

#print axioms graph_class

theorem along_product :
    letI := source_noetherian p W
    letI := c.smooth
    letI := c.integral
    letI := proper_over B W g e
    let D := projectivize (B.f ≫ₘ p) (W.f ≫ₘ p) g W.qp
    let T := ((Cotangent.models p) W).2
    let a := alongSeries m B W g l r
    a 0 = 1 ∧ segAt m D = whitneySum (segAt m T) a := by
  have := source_noetherian p W
  have := c.smooth
  have := c.integral
  have := proper_over B W g e
  let D := projectivize (B.f ≫ₘ p) (W.f ≫ₘ p) g W.qp
  let T := ((Cotangent.models p) W).2
  let C := crossed B W
  let L := l.pull (across B W)
  have h := seg_product_at m (R:=C) W e c D T (across_square B W)
  rw [Line.pull_comp] at h
  dsimp only
  rw [← graph_series B W g e l c]
  exact ⟨DFunLike.ext _ _ (twist_normalized_at m C W.qp L (l.pull g)
    (across_charts B W l c).fibers).2,h⟩

/-- 余接束から定義した仮想接束の全 Chern 作用。 -/
theorem full_euler :
    letI := source_noetherian p W
    letI := c.smooth
    letI := c.integral
    letI := proper_over B W g e
    act (W.f ≫ₘ p) m (fullAlong B W g) = chern (alongSeries m B W g l r) := by
  have := source_noetherian p W
  have := c.smooth
  have := c.integral
  have := proper_over B W g e
  have h := along_product B W g e l c m
  exact relative_quotient _ _ m _ h.1 h.2

theorem full_rank {n : ℕ} (hn : r < n) (d : ℤ) :
    fullAlong B W g d n = 0 := by
  have := source_noetherian p W
  have := c.smooth
  have := c.integral
  have := proper_over B W g e
  let q := W.f ≫ₘ p
  have w : act q 0 (fullAlong B W g) n = act q 0 0 n := by
    rw [full_euler B W g e l c,(graph_class B W g e l c 0).2 _ hn,
      act_vanish q 0 0 _ (fun _ => rfl)]
  exact series_ext w d

theorem agree_six (n : ℕ) (hn : n ≤ 6) :
    letI := source_noetherian p W
    act (W.f ≫ₘ p) m (fullAlong B W g) n = tangentAlong m B W g n := by
  have := source_noetherian p W
  have := c.smooth
  have := c.integral
  have := proper_over B W g e
  rw [along_chern m B W g e l c n hn,full_euler B W g e l c,
    chern_head _ (along_product B W g e l c m).1 hn]

theorem along_vanish {n : ℕ} (h : r < n) (hn : n ≤ 6) :
    tangentAlong m B W g n = 0 := by
  have := source_noetherian p W
  rw [← agree_six B W g e l c m n hn]
  exact act_vanish _ _ _ _ (full_rank B W g e l c h)

#print axioms full_euler
#print axioms full_rank
#print axioms agree_six
#print axioms along_vanish
end

end Projective
end H4.Stacks433.EulerGeometry
end
