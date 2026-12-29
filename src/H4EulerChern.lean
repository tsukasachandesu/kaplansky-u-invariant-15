import H4EulerIntegral
import H4EulerSeries
import H4EulerChange

/-!
# 相対 Euler 列の Chern 作用

任意の W → B で底を変え、相対超平面束の差から 6 次までの Chern 作用を得る。
整数係数と任意の法で同じ射影化を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]
    (B W : Source p) [Smooth B.f] [GeometricallyIntegral B.f]
    (l : Line B.Y) {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

/-- W と射影束 B のファイバー積を W 上の源とみなす。 -/
def crossed : Source (W.f ≫ₘ p) :=
  overSource (W:=W) (Y:=totalSpace B W) (pullback.fst W.f B.f) pullback.condition

instance : Smooth (crossed B W).f :=
  inferInstanceAs (Smooth (pullback.fst W.f B.f))

instance : GeometricallyIntegral (crossed B W).f :=
  inferInstanceAs (GeometricallyIntegral (pullback.fst W.f B.f))

abbrev across : (crossed B W).Y ⟶ B.Y := pullback.snd W.f B.f

omit [CharZero k] [IsIntegral P] [Smooth p] in
theorem across_square : IsPullback (across B W) (crossed B W).f B.f W.f :=
  (IsPullback.of_hasPullback W.f B.f).flip

omit [CharZero k] [IsIntegral P] [Smooth p] in
theorem across_charts (chart : Fiber.Charts p B.f (frames l) r) :
    Fiber.Charts (W.f ≫ₘ p) (crossed B W).f (frames (l.pull (across B W))) r :=
  chart.pull_line (across_square B W) rfl

variable (g : W.Y ⟶ B.Y) (e : (g ≫ₘ B.f) = W.f)

include e in
omit [CharZero k] [IsIntegral P] [Smooth p] [Smooth B.f] [GeometricallyIntegral B.f] in
theorem proper_over : IsProper g := by
  have : IsProper (g ≫ₘ B.f) := by rw [e]; infer_instance
  exact IsProper.of_comp g B.f

abbrev secondCopy : Source (B.f ≫ₘ p) := crossed B B

abbrev other (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] :
    (secondCopy B).Y ⟶ B.Y := pullback.snd B.f B.f

theorem pull_identity {Z : Scheme.{0}} (L : Line Z) : L.pull (𝟙 Z) = L := by
  unfold Line.pull
  congr 1
  funext x z
  apply Units.ext
  change (𝟙 Z : Z ⟶ Z).stalkMap z (L.frame x z).val = (L.frame x z).val
  rw [Scheme.Hom.stalkMap_id]
  rfl
end

open Cotangent

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (m : ℤ)
    (B W : Source p) (g : W.Y ⟶ B.Y) (e : g ≫ₘ B.f = W.f)

/-- W 上で g に沿って測った仮想接束。余接束を W 上で射影化するので、
g に沿って Chow 類を引き戻す操作は使わない。 -/
def tangentAlong : ℕ → AddMonoid.End (CH W.Y m) :=
  letI := source_noetherian p W
  let A := projectivize (B.f ≫ₘ p) (W.f ≫ₘ p) g W.qp
  A7.relativeSeries (segAt m A) (segAt m ((Cotangent.models p) W).2)

theorem along_eight (M : Models p) :
    letI := proper_over B W g e
    tangentAlong 8 B W g = pulledCap (W:=B) (Y:=W) g e projections M := by
  have := proper_over B W g e
  have := source_noetherian p W
  let A := projectivize (B.f ≫ₘ p) (W.f ≫ₘ p) g W.qp
  rw [A7.pulled_relative,seg_moved M (W:=B) (Y:=W) g e A,tangentAlong,
    model_seg_at 8 W ((Cotangent.models p) W).2 (M W).2]
  rfl

theorem along_identity : tangentAlong m B B (𝟙 _) = tangentAt B m := by
  have := source_noetherian p B
  let M := Cotangent.models p
  rw [← model_action m M B,virtual_act_at,tangentAlong,model_seg_at m B _ (M B).1]

#print axioms along_eight
#print axioms along_identity

include e in
theorem along_push (d : DivisorCriterion g) (i : ℕ) (x : CH W.Y m) :
    letI := proper_over B W g e
    properPush g d m (tangentAlong m B W g i x) =
      tangentAt B m i (properPush g d m x) := by
  have := proper_over B W g e
  have := source_noetherian p W
  have := source_noetherian p B
  let M := Cotangent.models p
  let A := projectivize (B.f ≫ₘ p) (W.f ≫ₘ p) g W.qp
  obtain ⟨u⟩ := comparison_over (M B).1 A g (Category.comp_id g).symm
  obtain ⟨v⟩ := comparison_over (M B).2 (M W).2 g e.symm
  have f : g ≫ₘ B.f ≫ₘ p = W.f ≫ₘ p := by rw [← Category.assoc,e]
  rw [← model_action m M B,virtual_act_at]
  refine relative_natural (a:=segAt m A) (b:=segAt m (M W).2) (properPush g d m) ?_ ?_ i x
  · intro j y
    unfold segAt seriesAt
    rw [comparison_moment m u]
    exact moment_change_at m f _ _ _ d u.square _ y
  · intro j y
    unfold segAt seriesAt
    rw [comparison_moment m v]
    exact moment_change_at m f _ _ _ d v.square _ y

#print axioms along_push

variable (l : Line B.Y) {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

/-- W 上で O(1) を g に沿って引き戻し、もう一方の O(1) から引く。 -/
def alongSeries [Smooth B.f] [GeometricallyIntegral B.f] [IsProper g] (r : ℕ) :=
  letI := source_noetherian p W
  twisted r (c₁ W m (l.pull g)) (seriesAt m (crossed B W) (l.pull (across B W)) r)

include c e in
theorem along_terms :
    letI := c.smooth
    letI := c.integral
    letI := proper_over B W g e
    let s := alongSeries m B W g l r
    let v := tangentAlong m B W g
    (∀ n, n ≤ 6 → v n = Todd.virtual (fun _ => 0) s n) ∧
      Todd.t v = -Todd.t s ∧ Todd.t2 v = 4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s := by
  have := c.smooth
  have := c.integral
  have := proper_over B W g e
  have := source_noetherian p W
  let q := W.f ≫ₘ p
  let D := projectivize (B.f ≫ₘ p) q g W.qp
  let T := ((Cotangent.models p) W).2
  let C := crossed B W
  let L := l.pull (across B W)
  let H := difference L ((l.pull g).pull C.f)
  have sq := across_square B W
  have fR := c.base_change_line q sq
  have shift : seriesAt m C H r = alongSeries m B W g l r :=
    funext (twist_at m C W.qp L (l.pull g) fR)
  have h := seg_product_at m (R:=C) W e c D T sq
  rw [Line.pull_comp] at h
  have prod : segAt m D = whitneySum (segAt m T) (seriesAt m C H r) := h
  have z : seriesAt m C H r 0 = 1 :=
    DFunLike.ext _ _ (twist_normalized_at m C W.qp L (l.pull g) fR).2
  have := operators_commute_at q m
  have mul := (multiplicative (segAt m T) (seriesAt m C H r) (seg_zero_at m T) z
    (series_commute_at m _ _ _ _ _ _) (series_commute_at m _ _ _ _ _ _)
    (series_commute_at m _ _ _ _ _ _)).1
  dsimp only
  rw [← shift,tangentAlong]
  refine ⟨fun n hn => ?_,?_,?_⟩
  · rw [prod]
    exact A7.relative_cancel _ _ (seg_zero_at m T) z n hn
  · rw [seg_relative_at,prod,mul]
    abel
  rw [prod]
  exact vertical_second (operatorsAt q m) (segAt m T) (seriesAt m C H r) (seg_zero_at m T) z
    (series_mem_at q m _ _ _) (series_mem_at q m _ _ _)

#print axioms along_terms

include c e in
/-- 相対 Euler 列。左辺を求めるために W → B の平坦性は要らない。 -/
theorem along_chern (n : ℕ) (hn : n ≤ 6) :
    letI := c.smooth
    letI := c.integral
    letI := proper_over B W g e
    tangentAlong m B W g n = Todd.virtual (fun _ => 0) (alongSeries m B W g l r) n :=
  (along_terms m B W g e l c).1 n hn

include c in
theorem source_chern (n : ℕ) (hn : n ≤ 6) :
    letI := c.smooth
    letI := c.integral
    letI := source_noetherian p B
    let s := twisted r (c₁ B m l) (seriesAt m (secondCopy B) (l.pull (other B)) r)
    tangentAt B m n = Todd.virtual (fun _ => 0) s n := by
  have h := along_chern m B B (𝟙 _) (Category.id_comp B.f) l c n hn
  dsimp only [alongSeries] at h
  rw [along_identity,pull_identity] at h
  exact h

#check along_chern
#print axioms along_chern
#print axioms source_chern

include c e in
/-- 相対一次式を W 上の任意の Chow 類で評価する。 -/
theorem along_euler (x : CH W.Y m) :
    letI := c.smooth
    letI := c.integral
    letI := proper_over B W g e
    letI := source_noetherian p W
    let a := seriesAt m (crossed B W) (l.pull (across B W)) r
    let h := c₁ W m (l.pull g)
    Todd.t (tangentAlong m B W g) x =
      -Todd.t a x - (r+1) • (h^3) x + 3 • (h^2) (a 1 x) +
        3 • h (a 1 (a 1 x)) - 6 • h (a 2 x) := by
  have := c.smooth
  have := c.integral
  have := proper_over B W g e
  have := source_noetherian p W
  let C := crossed B W
  let L := l.pull (across B W)
  have z : seriesAt m C L r 0 = 1 :=
    DFunLike.ext _ _ (normalized_at m C L (across_charts B W l c).fibers).2
  have hh (i : ℕ) : Commute (c₁ W m (l.pull g)) (seriesAt m C L r i) :=
    moment_line_at m C L W.qp (l.pull g) (r+i)
  dsimp only
  rw [(along_terms m B W g e l c).2.1]
  exact cubic_apply r _ _ z hh (series_commute_at m C C L L r r) x

include c e in
theorem along_mod_two (x : CH W.Y 2) :
    letI := c.smooth
    letI := c.integral
    letI := proper_over B W g e
    letI := source_noetherian p W
    let a := seriesAt 2 (crossed B W) (l.pull (across B W)) r
    let h := c₁ W 2 (l.pull g)
    Todd.t (tangentAlong 2 B W g) x =
      (r+1) • (h^3) x + (h^2) (a 1 x) + h (a 1 (a 1 x)) + (-Todd.t a x) := by
  have := c.smooth
  have := c.integral
  have := proper_over B W g e
  have := source_noetherian p W
  dsimp only
  rw [along_euler 2 B W g e l c,← zero_add (-_ - _ + _ + _ - _),parity_terms,zero_sub]

#print axioms along_euler
#print axioms along_mod_two

end H4.Stacks433.EulerGeometry
end
