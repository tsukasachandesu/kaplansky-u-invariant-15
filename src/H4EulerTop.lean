import H4EulerGraded

/-!
# 射影束を相対次元と同数だけ切る場合の補正

超平面の順像と恒等作用の差を、同じ射影束の切断から作った v 倍として表す。
次数 3 の代表は二次補正にも作用するため、次数 6 の補正にはその一次項を差し引く。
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


namespace Hyperplane

section
variable {R : Type} [Ring R] (a : ℕ → R)

/-- 重み 3 の補正。 -/
def third : R := (-2 : ℤ) • (a 1 * (a 1 * a 1)) + (3 : ℤ) • (a 1 * a 2) - a 3

def thirdLinear : R :=
  let b := firstPolynomial a
  (-2 : ℤ) • (a 1 * (a 1 * b 1) + a 1 * (b 1 * a 1) + b 1 * (a 1 * a 1)) +
    (3 : ℤ) • (a 1 * b 2 + b 1 * a 2) - b 3

/-- 重み 6 の補正。係数は v² が掛かるので法 2 で選べる。 -/
def sixth : R := a 1 * (a 1 * a 4) + a 1 * (a 2 * a 3) + a 2 * a 4 + a 6

end

section
variable {R : Type} [CommRing R] (a : ℕ → R) (ha : a 0 = 1)
include ha

private theorem pair_zero : pairSum 0 a =
    -8*a 1^3*a 3 + 6*a 1^2*a 2^2 + 12*a 1^2*a 4 - 12*a 1*a 2*a 3 - 24*a 1*a 5 +
    4*a 2^3 + 48*a 2*a 4 - 30*a 3^2 + 4*a 6 := by
  norm_num [pairSum,evalPowers,Finset.sum_range_succ,Nat.choose,ha,nsmul_eq_mul]
  ring

private theorem top_comm (h8 : (8 : R) = 0) :
    cubicImage 0 a (powerImage 0 a) 0 = (-2 : ℤ) • third a ∧
      relativeImage 0 a = (-2 : ℤ) • thirdLinear a + (4 : ℤ) • sixth a := by
  constructor
  · norm_num [cubicImage,powerImage,third,ha,Todd.t,Todd.s3,zsmul_eq_mul]
    ring
  rw [relativeImage,pair_zero a ha]
  norm_num [cubicImage,powerImage,thirdLinear,firstPolynomial,sixth,Todd.t,Todd.s3,ha,
    nsmul_eq_mul,zsmul_eq_mul]
  linear_combination (2*a 1^6 - 9*a 1^4*a 2 + 20*a 1^3*a 3 - 3*a 1^2*a 2^2 - 8*a 1^2*a 4 -
    20*a 1*a 2*a 3 + 18*a 1*a 5 + 10*a 2^3 - 35*a 2*a 4 + 27*a 3^2 - 4*a 6) * h8

end

open scoped IsMulCommutative in
theorem top_terms {R : Type} [Ring R] (a : ℕ → R) (ha : a 0 = 1)
    (aa : ∀ i j, Commute (a i) (a j)) (h8 : (8 : R) = 0) :
    cubicImage 0 a (powerImage 0 a) 0 = (-2 : ℤ) • third a ∧
      relativeImage 0 a = (-2 : ℤ) • thirdLinear a + (4 : ℤ) • sixth a := by
  have := generated_comm a a aa aa aa
  let φ := (generated a a).subtype
  have e := top_comm (genLeft a a) (Subtype.ext ha) (Subtype.ext (by
    change φ 8 = φ 0
    rw [map_ofNat,map_zero,h8]))
  have h := congrArg φ e.1
  have u := congrArg φ e.2
  simp only [cubicImage,powerImage,third,Todd.t,Todd.s3,Nat.zero_le,if_true,
    map_sub,map_add,map_mul,map_pow,map_ofNat,map_neg,map_nsmul,map_zsmul] at h
  simp only [map_relativeImage,thirdLinear,sixth,map_add,map_sub,map_zsmul,map_mul,first_map] at u
  refine ⟨?_,u⟩
  simp only [cubicImage,powerImage,Nat.zero_le,if_true]
  exact h

#print axioms top_terms

open Cotangent

def topLift {P : Scheme.{0}} (s : ℕ → AddMonoid.End (Carrier P)) (z : Carrier P) :=
  third s z + timesV P (sixth s z)

/-- 最高次の切断と恒等作用との差にも、正の次数の切断と v だけを使う。 -/
theorem topLift_closed {X : Scheme.{0}} (s : ℕ → AddMonoid.End (Carrier X))
    (N : ℤ → AddSubgroup (Carrier X))
    (hv : ∀ d {z}, z ∈ N (d+3) → timesV X z ∈ N d)
    (hs : ∀ i : ℕ, 0 < i → ∀ {a z}, z ∈ N a → s i z ∈ N (a+i))
    {d : ℤ} {z : Carrier X} (hz : z ∈ N d) : topLift s z ∈ N (d+3) := by
  have two (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : s i (s j z) ∈ N (d+(j+i : ℕ)) := by
    rw [Nat.cast_add,← add_assoc]
    exact hs i hi (hs j hj hz)
  have three (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
      s 1 (s j (s k z)) ∈ N (d+(k+j+1 : ℕ)) := by
    rw [Nat.cast_add,← add_assoc]
    exact hs 1 (by decide) (two j k hj hk)
  have u : third s z ∈ N (d+3) := by
    change (-2 : ℤ) • s 1 (s 1 (s 1 z)) + (3 : ℤ) • s 1 (s 2 z) - s 3 z ∈ _
    let H := N (d+3)
    exact H.sub_mem (H.add_mem (H.zsmul_mem (three 1 1 (by decide) (by decide)) _)
      (H.zsmul_mem (two 1 2 (by decide) (by decide)) _)) (hs 3 (by decide) hz)
  refine (N _).add_mem u (hv _ ?_)
  change sixth s z ∈ N (d+3+3)
  rw [show d+3+3 = d+6 by omega]
  let H := N (d+6)
  exact H.add_mem (H.add_mem (H.add_mem (three 1 4 (by decide) (by decide))
    (three 2 3 (by decide) (by decide))) (two 2 4 (by decide) (by decide)))
    (hs 6 (by decide) hz)

section
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r) (M : Models p)

include c

theorem top_components (z : Carrier P) :
    let a := series B l r
    let t := (-2 : ℤ) • third a
    let v := (-2 : ℤ) • thirdLinear a + (4 : ℤ) • sixth a
    cuts B l (chernData M) r z = (z.1,z.2.1 + t z.1,z.2.2 + t z.2.1 + v z.1) := by
  let a := series B l r
  have := source_noetherian p B
  let f := (send B).comp (c₁ B 8 l ^ r)
  let u := pullB B 8
  let s := twisted 0 (c₁ B 8 l) (onSource B B l r)
  have ha : a 0 = 1 := DFunLike.ext _ _ (normalized B l c.fibers).2
  have t := top_terms a ha (series_commute B B l l r r) (eight_end P)
  have h (x : CH P 8) := images B l c (Nat.zero_add r).symm x
  have top (x : CH P 8) : f (u x) = x :=
    (c.projection B.qp 8 r le_rfl x).trans (if_pos rfl)
  rw [cut_formula B l c M (Nat.zero_add r).symm]
  change (f (u z.1),f (u z.2.1 + linearTerm s (u z.1)),
    f (u z.2.2 + linearTerm s (u z.2.1) + squareTerm s (u z.1))) = _
  rw [map_add,map_add,map_add,top,top,top,(h _).2.1,(h _).2.1,(h _).2.2,t.1,t.2]

theorem top_divided (z : Carrier P) :
    cuts B l (chernData M) r z = z +
      timesV P (topLift (fun i => cuts B l (chernData M) (r+i)) z) := by
  let a := series B l r
  let s := fun i => cuts B l (chernData M) (r+i)
  let b := firstPolynomial a
  have head (i : ℕ) (w : Carrier P) := (cut_components B l c M i w).1
  have lin (i : ℕ) (w : Carrier P) := (cut_components B l c M i w).2
  have hx : (third s z).1 = third a z.1 := by
    change (-2 : ℤ) • (s 1 (s 1 (s 1 z))).1 + (3 : ℤ) • (s 1 (s 2 z)).1 - (s 3 z).1 = _
    simp only [s,head]
    rfl
  have hy : (third s z).2.1 = third a z.2.1 + thirdLinear a z.1 := by
    change (-2 : ℤ) • (s 1 (s 1 (s 1 z))).2.1 + (3 : ℤ) • (s 1 (s 2 z)).2.1 - (s 3 z).2.1 =
      ((-2 : ℤ) • a 1 (a 1 (a 1 z.2.1)) + (3 : ℤ) • a 1 (a 2 z.2.1) - a 3 z.2.1) +
      ((-2 : ℤ) • (a 1 (a 1 (b 1 z.1)) + a 1 (b 1 (a 1 z.1)) + b 1 (a 1 (a 1 z.1))) +
        (3 : ℤ) • (a 1 (b 2 z.1) + b 1 (a 2 z.1)) - b 3 z.1)
    simp only [s,a,b,lin,head,map_add]
    abel
  have hv : (sixth s z).1 = sixth a z.1 := by
    change (s 1 (s 1 (s 4 z))).1 + (s 1 (s 2 (s 3 z))).1 + (s 2 (s 4 z)).1 + (s 6 z).1 = _
    simp only [s,head]
    rfl
  rw [top_components B l c M,topLift,map_add,Truncated.square]
  change (z.1,z.2.1 + (-2 : ℤ) • third a z.1,z.2.2 + (-2 : ℤ) • third a z.2.1 +
    ((-2 : ℤ) • thirdLinear a z.1 + (4 : ℤ) • sixth a z.1)) =
    (z.1 + (0+0),z.2.1 + ((-2 : ℤ) • (third s z).1 + 0),z.2.2 +
      ((-2 : ℤ) • (third s z).2.1 + (4 : ℤ) • (sixth s z).1))
  rw [hx,hy,hv,add_zero,add_zero,add_zero]
  exact Prod.ext rfl (Prod.ext rfl (by dsimp; abel))

theorem top_mem {d : ℤ} {z : Carrier P} (hz : z ∈ (corrected (chernData M).terms).M d) :
    topLift (fun i => cuts B l (chernData M) (r+i)) z ∈ (corrected (chernData M).terms).M (d+3) := by
  let C := corrected (chernData M).terms
  exact topLift_closed (fun i => cuts B l (chernData M) (r+i))
    (fun i => (C.M i).toAddSubgroup)
    (fun i {_} h => C.v_mem i h) (fun i _ {_ _} h => cut_graded B l c M i h) hz

theorem top_multiple {d : ℤ} {z : Carrier P} (hz : z ∈ (corrected (chernData M).terms).M d) :
    cuts B l (chernData M) r z - z ∈ (corrected (chernData M).terms).multiples d := by
  rw [top_divided B l c M,add_sub_cancel_left]
  exact ⟨_,top_mem B l c M hz,rfl⟩

#print axioms topLift_closed
#print axioms top_mem
#check top_multiple
#print axioms top_multiple

#print axioms top_components
#print axioms top_divided
end

end Hyperplane
end H4.Stacks433.EulerGeometry
end
