import H4EulerVanishing
import H4EulerShift

/-! # 射影束を相対次元未満だけ切って押す作用の明示的な v 倍表示

同じ射影束を繰り返し引き戻した上の切断のみを用いる。
相対次元 1 で必要な二次の補正は重み 5 の三つの積で与えられる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
local infixr:80 " ≫ₘ " => CategoryStruct.comp


section
variable {R : Type} [Ring R] (a : ℕ → R)

theorem low_cubic (ha : a 0 = 1) (h8 : (8 : R) = 0) (r : ℕ) (hr : 0 < r) :
    cubicImage r a (powerImage r a) 0 =
      if r = 1 then (-2 : ℤ) • (a 1 * a 1)
      else if r = 3 then (-4 : ℤ) • (1 : R) else 0 := by
  rcases le_or_gt r 3 with h | h
  · interval_cases r
    · norm_num [cubicImage,powerImage,ha,zsmul_eq_mul]
      have e := congrArg (fun t : R => t * (a 1 * a 1 - a 2)) h8
      rw [zero_mul] at e
      rw [← sub_eq_zero]
      exact Eq.trans (by noncomm_ring) e
    · norm_num [cubicImage,powerImage,ha,zsmul_eq_mul]
    · norm_num [cubicImage,powerImage,ha,zsmul_eq_mul]
  simp [cubicImage,powerImage,show ¬r≤0 by omega,show ¬r≤1 by omega,show ¬r≤2 by omega,
    show ¬r≤3 by omega,show r ≠ 1 by omega,show r ≠ 3 by omega]

private theorem cross_comm {S : Type} [CommRing S] (a : ℕ → S) (h8 : (8 : S) = 0) :
    remainder 1 a =
      (-2 : ℤ) • (a 1 * firstPolynomial a 1 + firstPolynomial a 1 * a 1) +
      (4 : ℤ) • (a 1 * a 4 + a 2 * a 3 + a 5) := by
  norm_num [remainder,firstPolynomial,Todd.t,Todd.s3,zsmul_eq_mul]
  linear_combination (a 1^5 + 3*a 1^2*a 3 - 3*a 1*a 2^2) * h8

open scoped IsMulCommutative in
theorem cross_image (aa : ∀ i j, Commute (a i) (a j)) (h8 : (8 : R) = 0) :
    remainder 1 a =
      (-2 : ℤ) • (a 1 * firstPolynomial a 1 + firstPolynomial a 1 * a 1) +
      (4 : ℤ) • (a 1 * a 4 + a 2 * a 3 + a 5) := by
  have := generated_comm a a aa aa aa
  let φ := (generated a a).subtype
  have e := cross_comm (genLeft a a) (Subtype.ext (by
    change φ 8 = φ 0
    rw [map_ofNat,map_zero,h8]))
  have t := congrArg φ e
  simp only [map_remainder,map_add,map_zsmul,map_mul,first_map] at t
  exact t
end

#print axioms low_cubic
#print axioms cross_image

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r) (M : Models p)

include c

theorem cut_components (i : ℕ) (z : Carrier P) :
    let a := series B l r
    let w := cuts B l (chernData M) (r+i) z
    w.1 = a i z.1 ∧ w.2.1 = a i z.2.1 + firstPolynomial a i z.1 := by
  let F := cuts B l (chernData M) (r+i)
  let q := A3.act p 0 (A4.segreSeries B l r) i
  have e := coefficients F q (cuts_shift B l (chernData M) (r+i)) (fun x =>
    (cuts_head B l _ _ x).trans (DFunLike.congr_fun (moment_mod8 B l c i).symm x))
  have head (x : CH P 8) : mod8End q x = series B l r i x :=
    DFunLike.congr_fun (moment_mod8 B l c i) x
  change (F z).1 = _ ∧ (F z).2.1 = _
  rw [← e]
  refine ⟨head _,?_⟩
  change mod8End q z.2.1 + Work.T06.linear F z.1 = _
  rw [head,show Work.T06.linear F = _ from cuts_linear B l c M i]

theorem uncut_components (hr : 0 < r) (z : Carrier P) :
    let a := series B l r
    let b := cubicImage r a (powerImage r a) 0
    cuts B l (chernData M) 0 z = (0,b z.1,b z.2.1 + remainder r a z.1) := by
  exact Hyperplane.below_components B l c M (Nat.add_zero r).symm hr z

/-- v 倍する前の作用。s i は r+i 回切った補正作用。 -/
def divided (r : ℕ) (s : ℕ → AddMonoid.End (Carrier P)) (z : Carrier P) : Carrier P :=
  if r = 1 then s 1 (s 1 z) + timesV P (s 1 (s 4 z) + s 2 (s 3 z) + s 5 z)
  else if r = 2 then timesV P (s 2 (s 2 z))
  else if r = 3 then (2 : ℤ) • z else 0

/-- 超平面を j 回切り、相対次元 m が正なら、同じ切断作用で商を明示できる。 -/
theorem below_divided {m j : ℕ} (e : r = m+j) (hm : 0 < m) (z : Carrier P) :
    cuts B l (chernData M) j z =
      timesV P (divided m (fun i => cuts B l (chernData M) (r+i)) z) := by
  rcases le_or_gt 4 m with h | h
  · rw [Hyperplane.below_zero B l c M (show j+4 ≤ r by omega),divided,
      if_neg (show m ≠ 1 by omega),if_neg (show m ≠ 2 by omega),
      if_neg (show m ≠ 3 by omega),map_zero]
    rfl
  have ha : series B l r 0 = 1 := DFunLike.ext _ _ (normalized B l c.fibers).2
  have aa : ∀ i j, Commute (series B l r i) (series B l r j) := series_commute B B l l r r
  have head (i : ℕ) (w : Carrier P) := (cut_components B l c M i w).1
  have lin (i : ℕ) (w : Carrier P) := (cut_components B l c M i w).2
  rw [Hyperplane.below_components B l c M e hm]
  rw [low_cubic (series B l r) ha (eight_end P) m hm]
  interval_cases m
  · rw [if_pos rfl,divided,if_pos rfl,map_add,Truncated.square,cross_image (series B l r) aa (eight_end P)]
    let a := series B l r
    let s := fun i => cuts B l (chernData M) (r+i)
    let b := firstPolynomial a 1
    change (0,(-2 : ℤ) • a 1 (a 1 z.1),(-2 : ℤ) • a 1 (a 1 z.2.1) +
      ((-2 : ℤ) • (a 1 (b z.1) + b (a 1 z.1)) +
      (4 : ℤ) • (a 1 (a 4 z.1) + a 2 (a 3 z.1) + a 5 z.1))) =
      (0 + 0,(-2 : ℤ) • (s 1 (s 1 z)).1 + 0,(-2 : ℤ) • (s 1 (s 1 z)).2.1 +
      (4 : ℤ) • ((s 1 (s 4 z)).1 + (s 2 (s 3 z)).1 + (s 5 z).1))
    simp only [s,a,b,head,lin,map_add,add_zero]
    abel
  · rw [if_neg (by decide),if_neg (by decide),divided,if_neg (by decide),if_pos rfl,
      Truncated.square,remainder,if_neg (by decide),if_pos rfl]
    rw [head,head]
    let a := series B l r 2
    change (0,0,0 + (4 : ℕ) • a (a z.1)) = (0,0,(4 : ℤ) • a (a z.1))
    rw [zero_add,← natCast_zsmul]
    rfl
  · rw [if_neg (by decide),if_pos rfl,divided,if_neg (by decide),if_neg (by decide),if_pos rfl,
      remainder,if_neg (by decide),if_neg (by decide)]
    change (0,(-4 : ℤ) • z.1,(-4 : ℤ) • z.2.1 + 0) =
      (0,(-2 : ℤ) • (2 : ℤ) • z.1,(-2 : ℤ) • (2 : ℤ) • z.2.1)
    rw [smul_smul,smul_smul,add_zero]
    rfl

theorem uncut_divided (hr : 0 < r) (z : Carrier P) :
    cuts B l (chernData M) 0 z =
      timesV P (divided r (fun i => cuts B l (chernData M) (r+i)) z) :=
  below_divided B l c M (Nat.add_zero r).symm hr z

#check below_divided
#print axioms below_divided
#print axioms cut_components
#check uncut_divided
#print axioms uncut_divided

end H4.Stacks433.EulerGeometry
end
