import H4EulerCutPush

/-!
# 整数 Chow 群で超平面の切断に補正を加える

法 8 で使う三つの成分を整数係数から一度に構成する。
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
variable {R : Type} [Ring R] (r : ℕ) (a : ℕ → R)

theorem power_top (i : ℕ) : powerImage r a (r+i) = a i := by
  simp [powerImage]

theorem cubic_top (i : ℕ) :
    cubicImage r a (powerImage r a) (r+i) = tangentTerm r a i := by
  unfold cubicImage tangentTerm firstPolynomial
  rw [Nat.add_assoc r i 3,Nat.add_assoc r i 2,Nat.add_assoc r i 1]
  simp only [power_top,add_smul,one_smul]
  abel

theorem quadratic_top (i : ℕ) :
    quadraticImage r a (r+i) = 4 * tangentSquare r a i - 7 * pairAt r a (r+i) := by
  rw [quadraticImage,cubicImage,Nat.add_assoc r i 3,Nat.add_assoc r i 2,Nat.add_assoc r i 1]
  simp only [cubic_top,tangentSquare]

end

section
open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (m : ℤ)
    (B : Source p) (l : Line B.Y) {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

/-- 直線束で n 回切る。各成分を幾何的な引き戻し、Chern 作用、順像で定める。 -/
def cutValue [Smooth B.f] [GeometricallyIntegral B.f] (n : ℕ) (x : CH P m) :
    CH P m × CH P m × CH P m :=
  letI := base_compact B
  letI := H4.Generic.Cycles.Diagonal.noeth p
  let y (j : ℕ) := (c₁ B m l ^ j) (pullB B m x)
  let d := tangentAt B m
  let f := properPush B.f (Work.T03.descend _ B) m
  (f (y n),
    f (Todd.t d (y n)) + n • f (y (n+3)),
    f (Todd.t2 d (y n)) + n • f (Todd.t d (y (n+3))) +
      (4*n + n.choose 2) • f (y (n+6)))

include c in
theorem cut_value (i : ℕ) (x : CH P m) :
    letI := c.smooth
    letI := c.integral
    letI := base_compact B
    letI := H4.Generic.Cycles.Diagonal.noeth p
    let a := A3.act p m (A4.segreSeries B l r)
    cutValue m B l (r+i) x = (a i x,firstPolynomial a i x,secondPolynomial r a i x) := by
  have := c.smooth
  have := c.integral
  have := base_compact B
  have := H4.Generic.Cycles.Diagonal.noeth p
  have z (j : ℕ) := source_push m B l c (r+j) x
  simp only [power_top,cubic_top,quadratic_top] at z
  dsimp only [cutValue]
  rw [Nat.add_assoc r i 3,Nat.add_assoc r i 6,(z i).1,(z i).2.1,(z i).2.2,
    (z (i+3)).1,(z (i+3)).2.1,(z (i+6)).1]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  let a := A3.act p m (A4.segreSeries B l r)
  change tangentTerm r a i x + (r+i) • a (i+3) x = firstPolynomial a i x
  rw [tangentTerm,AddMonoidHom.sub_apply]
  exact sub_add_cancel _ _

#check cut_value
#print axioms cut_value

end

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (B : Source p)
    [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)

/-- 切断回数 n が相対次元より小さくても、三成分が既存の補正作用と一致する。 -/
theorem all_cuts_eight (M : Models p) (n : ℕ) (x : CH P 8) :
    letI := base_compact B
    letI := H4.Generic.Cycles.Diagonal.noeth p
    cuts B l (chernData M) n (constTerm P x) = cutValue 8 B l n x := by
  have := base_compact B
  have := H4.Generic.Cycles.Diagonal.noeth p
  have := source_noetherian p B
  let h := c₁ B 8 l
  let d := cap M projections B
  let y := pullB B 8 x
  let z := tau d (Work.T06.lift (pullB B 8) (constTerm P x))
  have a : z.2.1 = Todd.t d y := by
    change pullB B 8 0 + Todd.t d y = _
    rw [map_zero,zero_add]
  have b : z.2.2 = Todd.t2 d y := by
    change pullB B 8 0 + Todd.t d (pullB B 8 0) + Todd.t2 d y = _
    rw [map_zero,map_zero,zero_add,zero_add]
  have e : tangentAt B 8 = d := by
    rw [← model_action 8 M B,A4.cap_act M (smooth_dimensions p M)]
  let f := properPush B.f (Work.T03.descend _ B) 8
  change Work.T06.lift f ((H h ^ n) z) = _
  rw [Two.Cuts.cut_power,a,b]
  dsimp only [cutValue]
  rw [e]
  change (f ((h^n) y),f ((h^n) (Todd.t d y) + n • (h^(n+3)) y),
    f ((h^n) (Todd.t2 d y) + n • (h^(n+3)) (Todd.t d y) +
      (4*n+n.choose 2) • (h^(n+6)) y)) = _
  rw [map_add,map_nsmul,map_add,map_add,map_nsmul,map_nsmul,
    (cap_move B l M n y).1,(cap_move B l M n y).2,(cap_move B l M (n+3) y).1]

theorem all_cuts_reduce (m : ℤ) (n : ℕ) (x : CH P 0) :
    let z := cutValue 0 B l n x
    cutValue m B l n (reduce m x) = (reduce m z.1,reduce m z.2.1,reduce m z.2.2) := by
  have := base_compact B
  have := H4.Generic.Cycles.Diagonal.noeth p
  have := source_noetherian p B
  let d := A4.virtualTangent (Cotangent.models p) B
  have comm (z : CH B.Y 0) := Todd.commute (reduce m) (tangentAt B 0) (tangentAt B m)
    (A3.act_reduce (B.f ≫ₘ p) m d) z
  have hyper (j : ℕ) :
      (c₁ B m l ^ j) (pullB B m (reduce m x)) =
        reduce m ((c₁ B 0 l ^ j) (pullB B 0 x)) := by
    suffices (((c₁ B m l ^ j).comp (pullB B m)).comp (reduce m)) =
        (reduce m).comp ((c₁ B 0 l ^ j).comp (pullB B 0)) from DFunLike.congr_fun this x
    apply ext_prime
    intro t
    change (c₁ B m l ^ j) (flatPull B.f m (prime m t)) =
      reduce m ((c₁ B 0 l ^ j) (flatPull B.f 0 (prime 0 t)))
    rw [flatPull_prime,flatPull_prime,← A3.hyper_eq,← A3.hyper_eq,A3.power_reduce]
  dsimp only [cutValue]
  simp only [hyper,← (comm _).1,← (comm _).2,map_add,map_nsmul,properPush_reduce]

#print axioms all_cuts_eight
#print axioms all_cuts_reduce

theorem cuts_from_integers (M : Models p) (n : ℕ) (x : CH P 0) :
    letI := base_compact B
    letI := H4.Generic.Cycles.Diagonal.noeth p
    let z := cutValue 0 B l n x
    cuts B l (chernData M) n (constTerm P (reduce 8 x)) =
      (reduce 8 z.1,reduce 8 z.2.1,reduce 8 z.2.2) :=
  (all_cuts_eight B l M n _).trans (all_cuts_reduce B l 8 n x)

#print axioms cuts_from_integers

end H4.Stacks433.EulerGeometry
end
