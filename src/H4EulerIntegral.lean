import H4EulerModels

/-!
# 余接束の射影化からの整数係数 Euler 式

射影化の比較と二つのグラフの順像を同じ係数で行う。
m = 0 は整数 Chow 群であり、m が 8 を割るという仮定は要らない。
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

open Cotangent
variable {k : Type} [Field k] [CharZero k] (m : ℤ)

section
variable {X Y : Scheme.{0}} {q : X ⟶ Spec (.of k)} {s : Y ⟶ Spec (.of k)}
    [IsIntegral X] [Smooth q] [Smooth s] [QuasiCompact q] [AlgebraicGeometry.IsNoetherian X]

theorem segre_action (A : Source q) [Smooth A.f] [GeometricallyIntegral A.f]
    (l : Line A.Y) {r : ℕ} (c : Fiber.Charts q A.f (frames l) r) :
    A3.act q m (A4.segreSeries A l r) = seriesAt m A l r := by
  have := source_noetherian q A
  funext j
  rw [A4.segre_act A l (Fiber.relative_dim A l c),A4.moments,A3.hyper_eq]

theorem tangent_action [IsIntegral Y] {f : X ⟶ Y} (A : Projectivization s q f) :
    A3.act q m (A4.tangent A) = Todd.virtual (fun _ => 0) (segAt m A) := by
  have z : A3.act q m 0 = fun _ => 0 :=
    funext fun i => act_vanish q m 0 i (fun _ => rfl)
  funext i
  rw [A4.tangent,A3.virtual,segre_action m A.space A.hyperplane ((covered s).charts A),z]

end

variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]

/-- 始域と標的の仮想接束を Stacks の次数別作用から直接読む。 -/
def tangentAt (W : Source p) (m : ℤ) : ℕ → AddMonoid.End (CH W.Y m) :=
  letI := source_noetherian p W
  A3.act (W.f ≫ₘ p) m (A4.virtualTangent (Cotangent.models p) W)

theorem virtual_act_at (M : Models p) (W : Source p) :
    letI := source_noetherian p W
    A3.act (W.f ≫ₘ p) m (A4.virtualTangent M W) =
      A7.relativeSeries (segAt m (M W).1) (segAt m (M W).2) := by
  have := source_noetherian p W
  funext i
  rw [A4.virtualTangent,A3.virtual,tangent_action,tangent_action]
  rfl

theorem model_action (M : Models p) (W : Source p) :
    letI := source_noetherian p W
    A3.act (W.f ≫ₘ p) m (A4.virtualTangent M W) = tangentAt W m := by
  have := source_noetherian p W
  rw [tangentAt,virtual_act_at,virtual_act_at,model_seg_at m W (M W).1 ((Cotangent.models p) W).1,
    model_seg_at m W (M W).2 ((Cotangent.models p) W).2]

theorem tangent_relative (M : Models p) (W : Source p) :
    letI := source_noetherian p W
    Todd.t (tangentAt W m) = Todd.t (segAt m (M W).2) - Todd.t (segAt m (M W).1) := by
  have := source_noetherian p W
  rw [← model_action m M W,virtual_act_at,seg_relative_at]

#print axioms segre_action
#print axioms model_action
#print axioms tangent_relative

section
variable {S T : Scheme.{0}}
    {s : S ⟶ Spec (.of k)} [IsIntegral S] [Smooth s] [AlgebraicGeometry.IsNoetherian S]
    {t : T ⟶ Spec (.of k)} [Smooth t] [AlgebraicGeometry.IsNoetherian T]

omit [IsIntegral S] in
theorem pull_tangent {i : S ⟶ P} {j : T ⟶ P}
    (A : Projectivization p s i) (B : Projectivization p t j)
    (g : T ⟶ S) [Smooth g] [GeometricallyIntegral g] [IsProper g] (e : g ≫ₘ s = t)
    (eq : j = g ≫ₘ i) (x : CH S m) :
    flatPull g m (Todd.t (segAt m A) x) = Todd.t (segAt m B) (flatPull g m x) := by
  obtain ⟨c⟩ := comparison_over A B g eq
  exact (Todd.commute _ (segAt m A) (segAt m B) (fun _ => comparison_pull m c e _) x).1

variable {f : T ⟶ S} {l : Line T} {r : ℕ} {R : Source t} {u : R.Y ⟶ T}
    [Smooth R.f] [GeometricallyIntegral R.f] [IsIntegral T]

omit [AlgebraicGeometry.IsNoetherian S] in
/-- グラフ比較から、底の接束と相対接束の二つに分ける。 -/
theorem bundle_tangent (qp : QuasiProjective t) (e : (f ≫ₘ s) = t)
    (c : Fiber.Charts s f (frames l) r)
    (D : Projectivization t t (𝟙 T)) (A : Projectivization s t f)
    (sq : IsPullback u R.f f f) :
    Todd.t (segAt m D) = Todd.t (segAt m A) +
      Todd.t (twisted r (first l qp m) (seriesAt m R (l.pull u) r)) := by
  let L := l.pull u
  let H := difference L (l.pull R.f)
  have a := seg_identity_at m qp e c D A sq
  have fR := c.base_change_line t sq
  have z : seriesAt m R H r 0 = 1 :=
    DFunLike.ext _ _ (twist_normalized_at m R qp L l fR).2
  have prod := (multiplicative (segAt m A) (seriesAt m R H r) (seg_zero_at m A) z
    (series_commute_at m _ _ _ _ _ _) (series_commute_at m _ _ _ _ _ _)
    (series_commute_at m _ _ _ _ _ _)).1
  have shift : seriesAt m R H r = twisted r (first l qp m) (seriesAt m R L r) :=
    funext (twist_at m R qp L l fR)
  rw [a,prod,shift]

#print axioms pull_tangent
#print axioms bundle_tangent
end

/-- 基底変換による超平面の順像を底に移し、捩じりの三次式を評価する。 -/
theorem bundle_cubic {X : Scheme.{0}} {s : X ⟶ Spec (.of k)} [Smooth s]
    [AlgebraicGeometry.IsNoetherian X] (V : Source s) [Smooth V.f] [GeometricallyIntegral V.f]
    {t : V.Y ⟶ Spec (.of k)} [Smooth t] (eq : V.f ≫ₘ s = t)
    (R : Source t) [Smooth R.f] [GeometricallyIntegral R.f]
    {j : R.Y ⟶ V.Y} (sq : IsPullback j R.f V.f V.f) (l : Line V.Y) {r : ℕ}
    (chart : Fiber.Charts s V.f (frames l) r) (x : CH X m) :
    letI := source_noetherian s V
    let h := c₁ V m l
    let b := seriesAt m R (l.pull j) r
    let a := seriesAt m V l r
    let u := pullB V m
    (-Todd.t (twisted r h b)) (u x) =
      -u (Todd.t a x) - (r+1) • (h^3) (u x) + 3 • (h^2) (u (a 1 x)) +
        3 • h (u (a 1 (a 1 x))) - 6 • h (u (a 2 x)) := by
  subst t
  have := source_noetherian s V
  let h := c₁ V m l
  let b := seriesAt m R (l.pull j) r
  let a := seriesAt m V l r
  let u := pullB V m
  have move (i : ℕ) (y : CH X m) : u (a i y) = b i (u y) :=
    moment_pull_at m rfl V R l sq (r+i) y
  have z : b 0 = 1 := DFunLike.ext _ _
    (normalized_at m R _ (chart.base_change_line (V.f ≫ₘ s) sq)).2
  have comm (i : ℕ) : Commute h (b i) :=
    moment_line_at m R (l.pull j) V.qp l (r+i)
  have cubic := cubic_apply r h b z comm (series_commute_at m R R _ _ r r) (u x)
  rw [← (Todd.commute u a b move x).1,← move 1 x,← move 1 (a 1 x),← move 2 x] at cubic
  exact cubic

#print axioms bundle_cubic

variable (W : Source p) (V : Source (W.f ≫ₘ p)) (l : Line V.Y)
    {r : ℕ} (chart : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)

/-- 底からの任意の引き戻しに対する Euler の一次式。
超平面の順像には次数別の整数作用をそのまま使う。 -/
theorem euler_all (x : CH W.Y m) :
    letI := source_noetherian p W
    letI := chart.smooth
    letI := chart.integral
    let u := pullB V m
    let F (j : ℕ) (y : CH W.Y m) := (c₁ V m l ^ j) (u y)
    let a := A3.act (W.f ≫ₘ p) m (A4.segreSeries V l r)
    Todd.t (tangentAt (composite W V) m) (u x) =
      u (Todd.t (tangentAt W m) x) + (-u (Todd.t a x) - (r+1) • F 3 x +
        3 • F 2 (a 1 x) + 3 • F 1 (a 1 (a 1 x)) - 6 • F 1 (a 2 x)) := by
  have := chart.smooth
  have := chart.integral
  have := source_noetherian p W
  have := source_noetherian _ V
  let M := Cotangent.models p
  let Y := composite W V
  have := source_noetherian p Y
  let A := projectivize (W.f ≫ₘ p) (Y.f ≫ₘ p) V.f Y.qp
  let R := changed (W:=W) (Y:=Y) V.f rfl V
  let j := pullback.snd V.f V.f
  have sq : IsPullback j R.f V.f V.f := (IsPullback.of_hasPullback V.f V.f).flip
  have eq : (V.f ≫ₘ W.f ≫ₘ p) = Y.f ≫ₘ p := (Category.assoc ..).symm
  let h := c₁ V m l
  let u := pullB V m
  have shift := bundle_tangent m (R:=R) (u:=j) Y.qp eq chart (M Y).1 A sq
  have same : first l Y.qp m = h := same_first_at m Y.qp V.qp l
  rw [same] at shift
  have s : u (Todd.t (segAt m (M W).1) x) = Todd.t (segAt m A) (u x) :=
    pull_tangent m (M W).1 A V.f eq (Category.comp_id V.f).symm x
  have t : u (Todd.t (segAt m (M W).2) x) = Todd.t (segAt m (M Y).2) (u x) :=
    pull_tangent m (M W).2 (M Y).2 V.f eq rfl x
  have cubic := bundle_cubic m V eq R sq l chart x
  dsimp only at cubic
  dsimp only
  rw [segre_action m V l chart,tangent_relative m M,tangent_relative m M,shift]
  rw [AddMonoidHom.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
    map_sub,s,t,pow_one,← cubic,sub_add_eq_sub_sub]
  exact sub_eq_add_neg _ _

#check euler_all
#print axioms euler_all

open B
theorem tangent_residue (M : Models p) (W : Source p) (m : ℤ) (hm : m ∣ 8) (x : CH W.Y 8) :
    residue m hm (Todd.t (cap M projections W) x) =
        Todd.t (tangentAt W m) (residue m hm x) ∧
    residue m hm (Todd.t2 (cap M projections W) x) =
        Todd.t2 (tangentAt W m) (residue m hm x) := by
  have := source_noetherian p W
  rw [model_cap M (Cotangent.models p),← A4.cap_act _ (smooth_dimensions p _) W]
  exact Todd.commute _ _ _ (residue_act m hm _ _) x

theorem fundamental_two (M : Models p) (Y : Source p) :
    residue 2 (by decide) (fundamental (chernData M) Y).2.1 =
      Todd.t (tangentAt Y 2) (prime 2 (genericPoint Y.Y)) := by
  have h := (tangent_residue M Y 2 (by decide) (prime 8 (genericPoint Y.Y))).1
  rw [residue_prime] at h
  exact h

#print axioms tangent_residue
#print axioms fundamental_two

/-- 法 2 の Chow 類について、定数項も明示した一次 Euler 式。 -/
theorem first_mod_two (x : CH W.Y 2) :
    letI := source_noetherian p W
    letI := chart.smooth
    letI := chart.integral
    let F (j : ℕ) (y : CH W.Y 2) := (c₁ V 2 l ^ j) (pullB V 2 y)
    let a := A3.act (W.f ≫ₘ p) 2 (A4.segreSeries V l r)
    let b := Todd.t (tangentAt W 2) x - Todd.t a x
    Todd.t (tangentAt (composite W V) 2) (pullB V 2 x) =
      (r+1) • F 3 x + F 2 (a 1 x) + F 1 (a 1 (a 1 x)) + F 0 b := by
  have := source_noetherian p W
  have := chart.smooth
  have := chart.integral
  dsimp only
  rw [euler_all 2 W V l chart,parity_terms,← map_sub]
  rfl

#print axioms first_mod_two

end H4.Stacks433.EulerGeometry
end
