import H4EulerPolarSeries
import H4EulerBase

/-!
# 二つの射影束からの順像と直交関係

自己ファイバー積での交代関係を押し下げる。相対次元 r 未満の
項が両端で消えるため、次数は 2r だけ下がる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry.Polar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
variable {G : Type} [AddCommGroup G] {R : Type} [Ring R]

def alternating (s : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n+1), (-1)^i * (s i * s (n-i))

theorem later (a b : AddMonoid.End G) {d : ℕ}
    (at_d : pairing a b d = 0) (nil : a^(d+1) = 0) {n : ℕ} (hn : d ≤ n) :
    pairing a b n = 0 := by
  induction n,hn using Nat.le_induction with
  | base => exact at_d
  | succ n h ih =>
    have stop : a^(n+1) = 0 := by
      rw [← Nat.add_sub_of_le (show d+1 ≤ n+1 by omega),pow_add,nil,zero_mul]
    rw [pairing,Finset.sum_range_succ,neg_pow a (n+1),stop,mul_zero,zero_mul,add_zero]
    refine Eq.trans ?_ (show pairing a b n * b = 0 by rw [ih,zero_mul])
    rw [pairing,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [mul_assoc,← pow_succ,show n+1-i=n-i+1 by omega]

theorem shift (s : ℕ → R) (r n : ℕ) (low : ∀ i, i < r → s i = 0)
    (h : alternating s (r+n+r) = 0) :
    alternating (fun i => s (r+i)) n = 0 := by
  let f := fun i => (-1:R)^i * (s i * s (r+n+r-i))
  have start : ∑ i ∈ Finset.range r, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    dsimp only [f]
    rw [low i (Finset.mem_range.mp hi),zero_mul,mul_zero]
  have last : ∑ i ∈ Finset.range r, f (r+(n+1)+i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    dsimp only [f]
    rw [low (r+n+r-(r+(n+1)+i)) (by omega),mul_zero,mul_zero]
  change ∑ i ∈ Finset.range (r+n+r+1), f i = 0 at h
  rw [show r+n+r+1=r+(n+1)+r by omega,Finset.sum_range_add,last,add_zero,
    Finset.sum_range_add,start,zero_add] at h
  have u : IsUnit ((-1:R)^r) := (isUnit_one.neg).pow r
  apply u.mul_right_inj.mp
  rw [mul_zero,alternating,Finset.mul_sum]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  dsimp only [f]
  rw [pow_add,mul_assoc,show r+n+r-(r+i)=r+(n-i) by omega]

theorem sign_apply (a : AddMonoid.End G) (n : ℕ) (x : G) :
    (((-1 : AddMonoid.End G)^n) * a) x = (-1:ℤ)^n • a x := by
  rw [← show ((↑(-1:ℤ)) : AddMonoid.End G) = -1 by simp,← Int.cast_pow,
    ← zsmul_eq_mul,AddMonoidHom.smul_apply]

end

#print axioms later
#print axioms shift

variable {k : Type} [Field k] [Infinite k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]
    (m : ℤ) (D : Source p) [Smooth D.f] [GeometricallyIntegral D.f] (l : Line D.Y)

theorem push_pair {n : ℕ}
    (h : pairing (rightOp m D D l) (leftOp m D D l) n = 0) :
    alternating (momAt m D l) n = 0 := by
  have := source_noetherian p D
  apply ext_prime
  intro x
  let b := Flag.liftPoint D.f x
  let z := prime m (Flag.liftPoint (prod₁ D D) b)
  let a := rightOp m D D l
  let c := leftOp m D D l
  have eq : both m D D (pairing a c n z) = 0 := by
    rw [show pairing a c n = 0 from h,AddMonoidHom.zero_apply,map_zero]
  have term (i j : ℕ) :
      both m D D ((a^i * c^j) z) = (momAt m D l i * momAt m D l j) (prime m x) := by
    have e := product_moment m D D l l i j b
    have d : prime m b = pullB D m (prime m x) := (flatPull_prime D.f m x).symm
    rw [d] at e
    exact e
  rw [pairing,AddMonoidHom.finsetSum_apply,map_sum] at eq
  rw [alternating,AddMonoidHom.finsetSum_apply,AddMonoidHom.zero_apply]
  refine Eq.trans ?_ eq
  apply Finset.sum_congr rfl
  intro i _
  rw [neg_pow,mul_assoc,sign_apply,sign_apply,map_zsmul,term]

theorem shifted_pair {r n : ℕ} (c : Fiber.Fibers p D.f (frames l) r)
    (h : pairing (rightOp m D D l) (leftOp m D D l) (r+n+r) = 0) :
    alternating (fun i => momAt m D l (r+i)) n = 0 :=
  shift _ r n (fun i hi => AddMonoidHom.ext ((normalized_at m D l c).1 i hi))
    (push_pair m D l h)

#print axioms push_pair
#print axioms shifted_pair

section
variable {R : Type} [Ring R] {s : ℕ → R}
    (unit : s 0 = 1) (comm : ∀ i j, Commute (s i) (s j))

include unit comm in
theorem degree_four (h : alternating s 4 = 0) :
    2*s 4 - 2*s 1*s 3 + s 2^2 = 0 := by
  norm_num [alternating,Finset.sum_range_succ,unit] at h
  rw [(comm 3 1).eq] at h
  rw [← h]
  noncomm_ring

include unit comm in
theorem degree_six (h : alternating s 6 = 0) :
    2*s 6 - 2*s 1*s 5 + 2*s 2*s 4 - s 3^2 = 0 := by
  norm_num [alternating,Finset.sum_range_succ,unit] at h
  rw [(comm 5 1).eq,(comm 4 2).eq] at h
  rw [← h]
  noncomm_ring

end

#print axioms degree_four
#print axioms degree_six

end H4.Stacks433.EulerGeometry.Polar
end
