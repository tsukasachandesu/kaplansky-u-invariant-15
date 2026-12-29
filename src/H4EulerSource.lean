import H4EulerOperators
import H4BGapProjective
import H4EulerChern

/-!
# 相対次元 0 を含む射影束の一次 Euler 式

仮想接束の標的と射影束の底が等しい場合、底の接束の項は消える。
W → B が平坦でなくても、W ×ₚ B 上の超平面束の差から一次・二次の
補正を計算できる。恒等射への適用から基本類上の Euler 式を得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
section

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)
    (B W : Source p) [Smooth B.f] [GeometricallyIntegral B.f]
    (l : Line B.Y) {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

variable (g : W.Y ⟶ B.Y) (e : (g ≫ₘ B.f) = W.f)

abbrev onSource (r : ℕ) :=
  letI := source_noetherian p W
  series (crossed B W) (l.pull (across B W)) r

include c in
/-- g の固有性は合成から従う。モデルには依存しない二つの補正作用。 -/
theorem pulled_pair :
    letI := proper_over B W g e
    let s := twisted r (c₁ W 8 (l.pull g)) (onSource B W l r)
    let v := pulledCap (W:=B) (Y:=W) g e projections M
    Todd.t v = -Todd.t s ∧ Todd.t2 v = 4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s := by
  have := proper_over B W g e
  have h := (along_terms 8 B W g e l c).2
  rw [along_eight B W g e M] at h
  exact h

include c in
theorem pulled_euler (x : CH W.Y 8) :
    letI := proper_over B W g e
    let a := onSource B W l r
    let h := c₁ W 8 (l.pull g)
    Todd.t (pulledCap (W:=B) (Y:=W) g e projections M) x =
      -Todd.t a x - (r+1) • (h^3) x + 3 • (h^2) (a 1 x) +
        3 • h (a 1 (a 1 x)) - 6 • h (a 2 x) := by
  have := proper_over B W g e
  have h := along_euler 8 B W g e l c x
  rw [along_eight B W g e M] at h
  exact h

omit [Smooth B.f] [GeometricallyIntegral B.f] in
theorem cap_identity :
    pulledCap (W:=B) (Y:=B) (𝟙 B.Y) (Category.id_comp B.f) projections M =
      cap M projections B := by
  have := source_noetherian p B
  rw [A7.pulled_relative,seg_moved M (W:=B) (Y:=B) (𝟙 B.Y) (Category.id_comp B.f) (M B).1]
  rfl

include c in
theorem source_terms :
    let s := twisted r (c₁ B 8 l) (onSource B B l r)
    let v := cap M projections B
    Todd.t v = -Todd.t s ∧ Todd.t2 v = 4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s := by
  have h := pulled_pair M B B l c (𝟙 B.Y) (Category.id_comp B.f)
  dsimp only at h
  rw [cap_identity,pull_identity] at h
  exact h

#print axioms source_terms
#check pulled_pair
#print axioms pulled_pair
#check pulled_euler
#print axioms pulled_euler
end

section

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y) {r : ℕ}
    (c : Fiber.Charts p B.f (frames l) r)

omit [IsIntegral P] in
theorem series_pull (d : ℕ) (x : CH P 8) :
    letI := source_noetherian p B
    pullB B 8 (mom B l d x) =
      mom (secondCopy B) (l.pull (other B)) d (pullB B 8 x) := by
  have := source_noetherian p B
  exact moment_pull_at 8 rfl B (secondCopy B) l (across_square B B) d x

omit [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P] in
include c in
theorem source_twist (M : Models p) :
    letI := source_noetherian p B
    let b := series (secondCopy B) (l.pull (other B)) r
    Todd.t (cap M projections B) = -Todd.t (twisted r (c₁ B 8 l) b) :=
  (source_terms M B l c).1

end

/-
## 標的自身を底とする射影束の一次 Euler 式

補正基本類の定数項は射影束のモーメントの三次 Newton 和から取る。
中間の源や標的の準射影表示を選ぶ必要はない。
-/
set_option maxHeartbeats 750000
section

open B Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]
    (V : Source p) (l : Line V.Y) {r : ℕ}
    (chart : Fiber.Charts p V.f (frames l) r)

/-- 標的自身が底なら、仮想接束に現れる二つの底の項が相殺する。 -/
theorem source_all (m : ℤ) (x : CH P m) :
    letI := chart.smooth
    letI := chart.integral
    letI := base_compact V
    letI := H4.Generic.Cycles.Diagonal.noeth p
    let u := pullB V m
    let h := c₁ V m l
    let a := A3.act p m (A4.segreSeries V l r)
    Todd.t (tangentAt V m) (u x) =
      -u (Todd.t a x) - (r+1) • (h^3) (u x) + 3 • (h^2) (u (a 1 x)) +
        3 • h (u (a 1 (a 1 x))) - 6 • h (u (a 2 x)) := by
  have := chart.smooth
  have := chart.integral
  have := base_compact V
  have := H4.Generic.Cycles.Diagonal.noeth p
  have := source_noetherian p V
  let M := Cotangent.models p
  have sq := across_square V V
  have shift := bundle_tangent m (R:=secondCopy V) V.qp rfl chart (M V).1 (M V).2 sq
  dsimp only
  rw [segre_action m V l chart,tangent_relative m M,shift,
    AddMonoidHom.sub_apply,AddMonoidHom.add_apply,sub_add_cancel_left]
  exact bundle_cubic m V rfl (secondCopy V) sq l chart x

#print axioms source_all

/-- 任意の法 2 の類に対して、定数項を底の三次 Newton 和から作る。 -/
theorem source_mod_two (x : CH P 2) :
    letI := chart.smooth
    letI := chart.integral
    letI := base_compact V
    letI := H4.Generic.Cycles.Diagonal.noeth p
    let F (j : ℕ) (y : CH P 2) := (c₁ V 2 l ^ j) (pullB V 2 y)
    let a := A3.act p 2 (A4.segreSeries V l r)
    Todd.t (tangentAt V 2) (pullB V 2 x) =
      (r+1) • F 3 x + F 2 (a 1 x) + F 1 (a 1 (a 1 x)) + F 0 (-Todd.t a x) := by
  have := chart.smooth
  have := chart.integral
  have := base_compact V
  have := H4.Generic.Cycles.Diagonal.noeth p
  dsimp only
  rw [source_all V l chart 2 x,← zero_add (-_ - _ + _ + _ - _),parity_terms,
    zero_sub,pow_one,pow_zero,map_neg]
  rfl

#print axioms source_mod_two

theorem source_first (M : Models p) :
    letI := chart.smooth
    letI := chart.integral
    letI := base_compact V
    letI := H4.Generic.Cycles.Diagonal.noeth p
    EulerFirst V l r (residue 2 (by decide) (fundamental (chernData M) V).2.1) := by
  have := chart.smooth
  have := chart.integral
  have := base_compact V
  have := H4.Generic.Cycles.Diagonal.noeth p
  have := source_noetherian p V
  let x := prime 2 (genericPoint P)
  refine ⟨-Todd.t (seriesAt 2 V l r) x,(fundamental_two M V).trans ?_⟩
  have e := source_mod_two V l chart x
  dsimp only at e
  rw [segre_action 2 V l chart] at e
  exact (congrArg (fun y : CH V.Y 2 => Todd.t (tangentAt V 2) y)
    (flatPull_top V.f 2).symm).trans e

#print axioms source_first

section
variable [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y) {r : ℕ}
    (c : Fiber.Charts p B.f (frames l) r)

include c in
theorem source_euler (M : Models p) (x : CH P 8) :
    let a := series B l r
    let u := pullB B 8
    let h := c₁ B 8 l
    Todd.t (cap M projections B) (u x) =
      -u (Todd.t a x) - (r+1) • (h^3) (u x) + 3 • (h^2) (u (a 1 x)) +
        3 • h (u (a 1 (a 1 x))) - 6 • h (u (a 2 x)) := by
  have := source_noetherian p B
  have h := source_all B l c 8 x
  dsimp only at h
  rw [segre_action 8 B l c,← model_action 8 M B,A4.cap_act M (smooth_dimensions p M)] at h
  exact h

#print axioms source_euler
end

end

section
open Cotangent B
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]

/-- 余接層に自明な一本を加えた射影化は局所の枠から直接構成する。 -/
theorem cotangent_first (W : Source p) {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [Smooth s] (j : W.Y ⟶ X) :
    letI := source_noetherian p W
    let D := projectivize s (W.f ≫ₘ p) j W.qp
    B.EulerFirst D.space D.hyperplane (Order.height (genericPoint X)).toNat
      (residue 2 (by decide)
        (fundamental (chernData (models p)) (composite W D.space)).2.1) := by
  let D := projectivize s (W.f ≫ₘ p) j W.qp
  exact B.euler_first W D.space D.hyperplane ((covered s).charts D) (models p)

#check cotangent_first
#print axioms cotangent_first

variable (B W : Source p) (l : Line B.Y) {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)
    (g : W.Y ⟶ B.Y) (e : (g ≫ₘ B.f) = W.f)

theorem pulled_two (M : Models p) (x : CH W.Y 8) :
    letI := c.smooth
    letI := c.integral
    letI := proper_over B W g e
    letI := source_noetherian p W
    let h := c₁ W 2 (l.pull g)
    let z := residue 2 (by decide) x
    let C := crossed B W
    let a (y : CH W.Y 2) := properPush C.f (Work.T03.descend _ C) 2
      ((c₁ C 2 (l.pull (across B W)) ^ (r+1)) (pullB C 2 y))
    residue 2 (by decide) (Todd.t (pulledCap (W:=B) (Y:=W) g e projections M) x) =
      (r+1) • (h^3) z + (h^2) (a z) + h (a (a z)) +
        residue 2 (by decide) (-Todd.t (onSource B W l r) x) := by
  have := c.smooth
  have := c.integral
  have := proper_over B W g e
  have := source_noetherian p W
  let C := crossed B W
  let a (y : CH W.Y 2) := properPush C.f (Work.T03.descend _ C) 2
    ((c₁ C 2 (l.pull (across B W)) ^ (r+1)) (pullB C 2 y))
  have ha (y : CH W.Y 8) : residue 2 (by decide) (onSource B W l r 1 y) =
      a (residue 2 (by decide) y) :=
    reduce_moment C _ _ _ (r+1) y
  let v := pulled_euler M B W l c g e x
  dsimp only at v
  have h := congrArg (residue (P:=W.Y) 2 (by decide)) (v.trans (zero_add _).symm)
  rw [parity_cubic,reduce_power W (l.pull g),reduce_power W (l.pull g),
    reduce_line W (l.pull g),ha,ha,ha,zero_sub] at h
  exact h

#check pulled_two
#print axioms pulled_two
end

end H4.Stacks433.EulerGeometry

namespace H4.Stacks433.B

/-- 中間の底を含む形と標的自身を底とする形の共通の入口。 -/
alias euler_first_all := euler_first
alias source_first_all := EulerGeometry.source_first

#check euler_first_all
#print axioms euler_first_all
#check source_first_all
#print axioms source_first_all

end H4.Stacks433.B
end
