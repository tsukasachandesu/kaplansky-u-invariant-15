import H4EulerFull

/-!
# 相対 Euler 式の二項展開

射影束の超平面束を底からの直線束で捻るとき、Chern 作用の各係数を
射影束の基底の独立性で決める。係数環での割り算を使わない。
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
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- 下三角の和の添字を i+t = j で入れ替える。 -/
private theorem triangle_sum (d : ℕ) (f : ℕ → ℕ → B) :
    (∑ i ∈ Finset.range (d+1), ∑ k ∈ Finset.range (d-i+1), f i k) =
      ∑ j ∈ Finset.range (d+1), ∑ i ∈ Finset.range (j+1), f i (j-i) := by
  let b := fun i j : ℕ => if i ≤ j then f i (j-i) else 0
  have left (i : ℕ) (hi : i ≤ d) :
      ∑ k ∈ Finset.range (d-i+1), f i k = ∑ j ∈ Finset.range (d+1), b i j := by
    have eq : d+1 = i + (d-i+1) := by omega
    rw [eq,Finset.sum_range_add (b i) i,Finset.sum_eq_zero (s:=Finset.range i),zero_add]
    · simp [b]
    intro k hk
    exact if_neg (Nat.not_le.mpr (Finset.mem_range.mp hk))
  calc
    _ = ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1), b i j :=
      Finset.sum_congr rfl fun i hi => left i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h : j+1 ≤ d+1 := Finset.mem_range.mp hj
      rw [← Finset.sum_subset (Finset.range_mono h) (f:=fun i => b i j) (by
        intro i _ hi
        exact if_neg (by simp only [Finset.mem_range] at hi; omega))]
      exact Finset.sum_congr rfl fun i hi =>
        if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- c(E ⊗ L) の n 次成分。d は E の階数、v は L の第一 Chern 作用。 -/
def tensorCoeffs (d : ℕ) (v : AddMonoid.End A) (a : ℕ → AddMonoid.End A) (n : ℕ) :
    AddMonoid.End A :=
  ∑ i ∈ Finset.range (n+1), (d-i).choose (n-i) • (v^(n-i) * a i)

variable (u : A →+ B) (h : AddMonoid.End B)

private def evaluate (a : ℕ → AddMonoid.End A) (d : ℕ) (x : A) :=
  ∑ i ∈ Finset.range (d+1), (h^(d-i)) (u (a i x))

private theorem evaluate_translate (k : AddMonoid.End B) (v : AddMonoid.End A)
    (comm : Commute k h) (move : ∀ i : ℕ, ∀ x, u ((v^i) x) = (k^i) (u x))
    (a : ℕ → AddMonoid.End A) (d : ℕ) (x : A) :
    evaluate u (k+h) a d x = evaluate u h (tensorCoeffs d v a) d x := by
  let f := fun i j : ℕ =>
    (d-i).choose j • ((h^(d-i-j)) (u ((v^j) (a i x))))
  calc
    _ = ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d-i+1), f i j := by
      unfold evaluate
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [comm.add_pow,AddMonoidHom.coe_finsetSum,Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold f
      rw [← Nat.cast_comm,← nsmul_eq_mul,AddMonoidHom.nsmul_apply,
        (comm.pow_pow j (d-i-j)).eq,move]
      rfl
    _ = _ := by
      rw [triangle_sum]
      unfold evaluate
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tensorCoeffs,AddMonoidHom.coe_finsetSum,Finset.sum_apply,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      unfold f
      rw [AddMonoidHom.nsmul_apply,map_nsmul,map_nsmul,show d-i-(j-i) = d-j by omega]
      rfl

private theorem evaluate_eq (r : ℕ) (a : ℕ → AddMonoid.End A) (x : A) :
    evaluate u h a (r+1) x =
      powers r u h (fun i => a (i.val+1) x) + (h^(r+1)) (u (a 0 x)) := by
  unfold evaluate
  rw [Finset.sum_range_succ',Nat.sub_zero]
  refine congrArg (· + (h^(r+1)) (u (a 0 x))) ?_
  change _ = ∑ i : Fin (r+1), (h^(r-i.val)) (u (a (i.val+1) x))
  rw [Fin.sum_univ_eq_sum_range (fun i => (h^(r-i)) (u (a (i+1) x))) (r+1)]
  simp only [Nat.add_sub_add_right]

private theorem unique_relation {r : ℕ} (p : B →+ A)
    (norm : ∀ j : ℕ, j ≤ r → ∀ x, p ((h^j) (u x)) = if j = r then x else 0)
    (a b : ℕ → AddMonoid.End A) (unit : a 0 = b 0)
    (E : ∀ x : A, evaluate u h a (r+1) x = evaluate u h b (r+1) x)
    {n : ℕ} (hn : n ≤ r+1) : a n = b n := by
  obtain _ | i := n
  · exact unit
  apply DFunLike.ext
  intro x
  have eq := E x
  rw [evaluate_eq,evaluate_eq,unit] at eq
  have w := independent r u h p norm (congrArg (pushes r h p) (add_right_cancel eq))
  exact congrFun w ⟨i,by omega⟩

#print axioms unique_relation
end

section
variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]
    [QuasiCompact p] (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

variable (m : ℤ) (q : QuasiProjective p) (L : Line X)

include c q

/-- H を l − π*L として、H の冪の順像を反転した係数を求める。 -/
theorem tensor_formula {n : ℕ} (hn : n ≤ r+1) :
    coeffs B (difference l (L.pull B.f)) m r n =
    tensorCoeffs (r+1) (Work.T06.first L q m) (coeffs B l m r) n := by
  have := source_noetherian p B
  let H := difference l (L.pull B.f)
  let h := c₁ B m H
  let k := c₁ B m (L.pull B.f)
  let v := Work.T06.first L q m
  let a := coeffs B l m r
  let b := fun i => momAt m B H (r+i)
  have norm := twist_norm B l c m q L
  have unit : b 0 = 1 := DFunLike.ext _ _ (twist_normalized_at m B q l L c.fibers).2
  have az : a 0 = 1 :=
    chern_zero _ (DFunLike.ext _ _ (normalized_at m B l c.fibers).2)
  have comm : Commute k h := first_commute B.qp _ _ _
  have e : k + h = c₁ B m l := by
    have eq : h = c₁ B m l - k := difference_first B.qp _ _ m
    rw [eq]
    exact (add_comm k _).trans (sub_add_cancel _ _)
  refine unique_relation (pullB B m) h (sendAt m B) norm (chern b)
    (tensorCoeffs (r+1) v a) ?_ ?_ hn
  · rw [chern_zero _ unit,tensorCoeffs,Finset.sum_range_one,Nat.sub_zero,Nat.sub_zero,
      Nat.choose_zero_right,one_nsmul,pow_zero,one_mul,az]
  intro x
  have zero : evaluate (pullB B m) h (chern b) (r+1) x = 0 :=
    equation_zero (pullB B m) h (sendAt m B) b norm (fun _ _ => rfl)
      (twist_ext B l c m q L) (Nat.lt_succ_self r) x
  rw [zero,← evaluate_translate (pullB B m) h k v comm (pull_power m B q L),e]
  exact (euler B l c m x).symm

#print axioms tensor_formula
end

open Cotangent A3 PowerSeries
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (B W : Source p)
    (g : W.Y ⟶ B.Y) (e : (g ≫ₘ B.f) = W.f) (l : Line B.Y) {r : ℕ}
    (c : Fiber.Charts p B.f (frames l) r) (m : ℤ)

include e c

/-- W 上の Chern 作用を、W に引き戻した射影束の各 Chern 作用と
g の超平面束で明示する。 -/
theorem euler_coeff {n : ℕ} (hn : n ≤ r+1) :
    letI := source_noetherian p W
    letI := c.smooth
    letI := c.integral
    act (W.f ≫ₘ p) m (fullAlong B W g) n =
      tensorCoeffs (r+1) (c₁ W m (l.pull g))
        (coeffs (crossed B W) (l.pull (across B W)) m r) n := by
  have := source_noetherian p W
  have := c.smooth
  have := c.integral
  have := proper_over B W g e
  rw [full_euler B W g e l c,← graph_series B W g e l c]
  exact tensor_formula (crossed B W) (l.pull (across B W))
    (across_charts B W l c) m W.qp (l.pull g) hn

theorem top_zero :
    letI := source_noetherian p W
    letI := c.smooth
    letI := c.integral
    ∑ i ∈ Finset.range (r+2),
      (c₁ W m (l.pull g) ^ (r+1-i)) * coeffs (crossed B W) (l.pull (across B W)) m r i = 0 := by
  have := source_noetherian p W
  have := c.smooth
  have := c.integral
  have h := euler_coeff B W g e l c m (n:=r+1) le_rfl
  rw [act_vanish _ _ _ _ (full_rank B W g e l c (Nat.lt_succ_self r))] at h
  simpa only [tensorCoeffs,Nat.choose_self,one_nsmul] using h.symm

theorem tangent_coeff {n : ℕ} (hn : n ≤ 6) (hr : n ≤ r+1) :
    letI := source_noetherian p W
    letI := c.smooth
    letI := c.integral
    tangentAlong m B W g n = tensorCoeffs (r+1) (c₁ W m (l.pull g))
        (coeffs (crossed B W) (l.pull (across B W)) m r) n := by
  have := source_noetherian p W
  exact (agree_six B W g e l c m n hn).symm.trans (euler_coeff B W g e l c m hr)

#print axioms euler_coeff
#print axioms top_zero
#print axioms tangent_coeff

end Projective
end H4.Stacks433.EulerGeometry
end
