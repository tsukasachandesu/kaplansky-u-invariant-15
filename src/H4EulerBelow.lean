import H4EulerIntegralCuts
import H4EulerShift

/-!
# 相対次元以下の回数の切断と整数係数の順像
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

namespace Hyperplane

theorem terms_many {R : Type} [Ring R] (h : R) (a : ℕ → R) (ha : a 0 = 1)
    (hc : ∀ i, Commute h (a i)) (aa : ∀ i j, Commute (a i) (a j)) (r j : ℕ) :
    let s := twisted (r+j) h a
    linearTerm (twisted r h a) = linearTerm s + j • h^3 ∧
      squareTerm (twisted r h a) =
        squareTerm s + j • (h^3 * linearTerm s) + (4*j + j.choose 2) • h^6 := by
  dsimp only
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨u,v⟩ := step h a ha hc aa (r+j)
    have four : 4 * h^6 = (4 : ℕ) • h^6 := by rw [nsmul_eq_mul]; norm_num
    have choose : (j+1).choose 2 = j + j.choose 2 := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
    rw [ih.1,ih.2,u,v,mul_add,← pow_add,four]
    simp only [choose,show 4 * (j+1) = 4*j + 4 by omega,show 3+3 = 6 by decide,
      add_smul,one_smul,smul_add,Nat.add_assoc]
    constructor <;> abel

#print axioms terms_many
end Hyperplane

private theorem apply_shift {G K : Type} [AddCommGroup G] [AddCommGroup K]
    (h t q : AddMonoid.End K) (f : K →+ G) (j : ℕ) (y : K)
    (comm : ∀ i : ℕ, (h^i) (t y) = t ((h^i) y) ∧ (h^i) (q y) = q ((h^i) y)) :
    f (t ((h^j) y)) + j • f ((h^(j+3)) y) =
      (f.comp (h^j)) ((t + j • (h^3)) y) ∧
    f (q ((h^j) y)) + j • f (t ((h^(j+3)) y)) + (4*j + j.choose 2) • f ((h^(j+6)) y) =
      (f.comp (h^j)) ((q + j • (h^3 * t) + (4*j + j.choose 2) • (h^6)) y) := by
  have hpow (n : ℕ) (z : K) : (h^j) ((h^n) z) = (h^(j+n)) z :=
    DFunLike.congr_fun (pow_add h j n).symm z
  constructor
  · change _ = f ((h^j) (t y + j • (h^3) y))
    rw [map_add,map_nsmul,hpow,map_add,map_nsmul,(comm j).1]
  change _ = f ((h^j) (q y + j • (h^3) (t y) + (4*j + j.choose 2) • (h^6) y))
  simp only [map_add,map_nsmul,hpow,(comm j).2,(comm (j+3)).1]

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (m : ℤ) (B : Source p) (l : Line B.Y)

theorem tangent_move (j : ℕ) (x : CH B.Y m) :
    let d := tangentAt B m
    let h := c₁ B m l ^ j
    h (Todd.t d x) = Todd.t d (h x) ∧ h (Todd.t2 d x) = Todd.t2 d (h x) := by
  have := source_noetherian p B
  let M := Cotangent.models p
  let h := c₁ B m l ^ j
  have go (A : Source (B.f ≫ₘ p)) [Smooth A.f] [GeometricallyIntegral A.f]
      (L : Line A.Y) (r i : ℕ) (y : CH B.Y m) :
      h (seriesAt m A L r i y) = seriesAt m A L r i (h y) :=
    DFunLike.congr_fun ((moment_line_at m A L B.qp l (r+i)).pow_left j).eq y
  dsimp only
  rw [← model_action m M B,virtual_act_at]
  refine Todd.commute h _ _ (relative_natural h (go _ _ _) (go _ _ _)) x

#print axioms tangent_move

open Hyperplane

/-- r = d+j の射影束を j 回切る。三成分がすべて残りの相対次元 d の式になる。 -/
theorem cut_below {d j : ℕ} (c : Fiber.Charts p B.f (frames l) (d+j)) (x : CH P m) :
    letI := c.smooth
    letI := c.integral
    letI := base_compact B
    letI := H4.Generic.Cycles.Diagonal.noeth p
    let a := A3.act p m (A4.segreSeries B l (d+j))
    cutValue m B l j x =
      (powerImage d a 0 x,cubicImage d a (powerImage d a) 0 x,relativeImage d a x) := by
  have := c.smooth
  have := c.integral
  have := base_compact B
  have := H4.Generic.Cycles.Diagonal.noeth p
  have := source_noetherian p B
  let C := crossed B B
  let L := l.pull (across B B)
  let h := c₁ B m l
  let b := seriesAt m C L (d+j)
  let u := pullB B m
  let f := properPush B.f (Work.T03.descend p B) m
  let D := tangentAt B m
  have hb : b 0 = 1 := DFunLike.ext _ _ (normalized_at m C L (across_charts B B l c).fibers).2
  have bb : ∀ i k, Commute (b i) (b k) := series_commute_at m C C L L _ _
  have hc (i : ℕ) : Commute h (b i) := moment_line_at m C L B.qp l _
  have t := (along_terms m B B (𝟙 _) (Category.id_comp B.f) l c).2
  dsimp only [alongSeries] at t
  rw [along_identity,pull_identity] at t
  have lin : Todd.t D = linearTerm (twisted (d+j) h b) := t.1
  have sq : Todd.t2 D = squareTerm (twisted (d+j) h b) := t.2.trans (square_eq (twisted (d+j) h b)).symm
  obtain ⟨e₁,e₂⟩ := terms_many h b hb hc bb d j
  rw [← lin] at e₁
  rw [← sq,← lin] at e₂
  obtain ⟨p₀,p₁,p₂⟩ := images_at B l c m (m:=d) (j:=j) rfl x
  rw [e₁] at p₁
  rw [e₂] at p₂
  have move := apply_shift h (Todd.t D) (Todd.t2 D) f j (u x)
    (fun i => tangent_move m B l i (u x))
  dsimp only
  rw [segre_action m B l c]
  exact Prod.ext p₀ (Prod.ext (move.1.trans p₁) (move.2.trans p₂))

#check cut_below
#print axioms cut_below

section
variable {R : Type} [Ring R]

/-- 三次式の順像。相対次元 1 の第二 Segre 項は整数では残る。 -/
def integralFirst (d : ℕ) (a : ℕ → R) : R :=
  if d = 1 then 6 * (a 1 * a 1) - 8 * a 2 else if d = 3 then -4 else 0

theorem cubic_integer (a : ℕ → R) (ha : a 0 = 1) (d : ℕ) (hd : 0 < d) :
    cubicImage d a (powerImage d a) 0 = integralFirst d a := by
  rcases lt_or_ge 3 d with h|h
  · simp [cubicImage,powerImage,integralFirst,hd.ne',show ¬d≤1 by omega,show ¬d≤2 by omega,
      show ¬d≤3 by omega,show d ≠ 1 by omega,show d ≠ 3 by omega]
  interval_cases d <;> norm_num [cubicImage,powerImage,integralFirst,ha,nsmul_eq_mul]
  noncomm_ring

theorem map_integralFirst {S : Type} [Ring S] (φ : R →+* S) (d : ℕ) (a : ℕ → R) :
    φ (integralFirst d a) = integralFirst d (φ ∘ a) := by
  simp only [integralFirst,Function.comp_apply,apply_ite φ,map_zero,map_neg,map_mul,map_ofNat,map_sub]

end

variable {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

include c in
/-- 残る相対次元が正のときの、整数係数での三成分の公式。 -/
theorem residual_cuts {j : ℕ} (hj : j < r) (x : CH P m) :
    letI := c.smooth
    letI := c.integral
    letI := base_compact B
    letI := H4.Generic.Cycles.Diagonal.noeth p
    let a := A3.act p m (A4.segreSeries B l r)
    cutValue m B l j x = (0,integralFirst (r-j) a x,integralRemainder (r-j) a x) := by
  have := c.smooth
  have := c.integral
  have := base_compact B
  have := H4.Generic.Cycles.Diagonal.noeth p
  let d := r-j
  have hd : 0 < d := Nat.sub_pos_of_lt hj
  have er : r = d+j := (Nat.sub_add_cancel hj.le).symm
  have zero : seriesAt m B l r 0 = 1 := DFunLike.ext _ _ (normalized_at m B l c.fibers).2
  have C : Fiber.Charts p B.f (frames l) (d+j) := by rw [← er]; exact c
  have t := cut_below m B l (d:=d) (j:=j) C x
  dsimp only at t ⊢
  rw [segre_action m B l C] at t
  have e : seriesAt m B l (d+j) = seriesAt m B l r := congrArg (seriesAt m B l) er.symm
  rw [e,cubic_integer _ zero d hd,relative_integer d _ zero
    (series_commute_at m B B l l r r) hd,powerImage,if_neg hd.not_ge] at t
  rw [segre_action m B l c]
  exact t

include c in
theorem integral_zero {j : ℕ} (hj : j+5 ≤ r) (x : CH P m) :
    letI := c.smooth
    letI := c.integral
    cutValue m B l j x = 0 := by
  have := c.smooth
  have := c.integral
  have t := residual_cuts m B l c (j:=j) (by omega) x
  simp only [integralFirst,integralRemainder,if_neg (show r-j ≠ 1 by omega),
    if_neg (show r-j ≠ 2 by omega),if_neg (show r-j ≠ 3 by omega),
    if_neg (show r-j ≠ 4 by omega)] at t
  exact t

#print axioms residual_cuts
#print axioms integral_zero

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  (r : A →+ B) (a : ℕ → AddMonoid.End A) (b : ℕ → AddMonoid.End B)

/-- 相対次元に達するまでの二つの補正も Segre 作用の制限と可換になる。 -/
theorem transport_residual (h : ∀ i z, r (a i z) = b i (r z)) (d : ℕ) (z : A) :
    r (integralFirst d a z) = integralFirst d b (r z) ∧
    r (integralRemainder d a z) = integralRemainder d b (r z) := by
  let D := Todd.compatibleOps r
  let c : ℕ → D := fun j => ⟨(a j,b j),h j⟩
  let f := (RingHom.fst (AddMonoid.End A) (AddMonoid.End B)).comp D.subtype
  let g := (RingHom.snd (AddMonoid.End A) (AddMonoid.End B)).comp D.subtype
  have eq : ∀ u : D, r (f u z) = g u (r z) := fun u => u.property z
  have e := eq (integralFirst d c)
  have e' := eq (integralRemainder d c)
  rw [map_integralFirst,map_integralFirst] at e
  rw [map_integralRemainder,map_integralRemainder] at e'
  exact ⟨e,e'⟩
#print axioms transport_residual
end

end H4.Stacks433.EulerGeometry
end
