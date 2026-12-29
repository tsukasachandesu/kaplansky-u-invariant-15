import H4EulerBundle

/-!
# 任意の相対次元での Euler 関係式

Segre 級数の逆級数を用いる。次数 d の式を超平面束の冪で試すと、
相対次元を r として d+i-r 次の畳み込みになる。各次数で
消滅を証明し、逆級数が次数 r+1 以下の多項式であることを得る。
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

open PowerSeries

section
variable {R : Type} [Ring R] (a : ℕ → R)

/-- 途中で打ち切らず Segre 級数全体を反転する。 -/
def chern (j : ℕ) := coeff j ((PowerSeries.mk a).invOfUnit 1)

theorem constant (h : a 0 = 1) : constantCoeff (PowerSeries.mk a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_mk,h]

theorem convolution (h : a 0 = 1) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), a (n-i) * chern a i = if n = 0 then 1 else 0 := by
  have e := congrArg (coeff n) (mul_invOfUnit (PowerSeries.mk a) 1 (constant a h))
  rw [coeff_mul,← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_one] at e
  simpa only [coeff_mk,chern,Prod.fst_swap,Prod.snd_swap,Nat.succ_eq_add_one] using e

theorem chern_zero (h : a 0 = 1) : chern a 0 = 1 := by
  simpa [h] using convolution a h 0

end

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (u : A →+ B) (h : AddMonoid.End B) (p : B →+ A) (a : ℕ → AddMonoid.End A)

def equation (d : ℕ) (x : A) : B :=
  ∑ j ∈ Finset.range (d+1), (h^(d-j)) (u (chern a j x))

theorem equation_succ (d : ℕ) (x : A) :
    equation u h a (d+1) x = h (equation u h a d x) + u (chern a (d+1) x) := by
  rw [equation,equation,Finset.sum_range_succ,Nat.sub_self,pow_zero,map_sum]
  refine congrArg (· + u (chern a (d+1) x)) (Finset.sum_congr rfl ?_)
  intro i hi
  rw [show d+1-i = d-i+1 by have := Finset.mem_range.mp hi; omega,pow_succ']
  rfl

variable {r : ℕ}
  (norm : ∀ j : ℕ, j ≤ r → ∀ x, p ((h^j) (u x)) = if j = r then x else 0)
  (high : ∀ j : ℕ, ∀ x, p ((h^(r+j)) (u x)) = a j x)

include norm high in
theorem test_equation (d i : ℕ) (hi : i ≤ r) (hd : r < d+i) (x : A) :
    p ((h^i) (equation u h a d x)) = 0 := by
  let n := d+i-r
  have nd : n ≤ d := by omega
  have zero : a 0 = 1 := by
    apply DFunLike.ext
    intro y
    exact (high 0 y).symm.trans ((norm r le_rfl y).trans (if_pos rfl))
  have w := convolution a zero n
  rw [if_neg (show n ≠ 0 by omega)] at w
  let ev : AddMonoid.End A →+ A := AddMonoidHom.mk' (fun f => f x) (fun _ _ => rfl)
  have v := congrArg ev w
  rw [map_sum,map_zero] at v
  unfold equation
  rw [map_sum,map_sum]
  refine Eq.trans ?_ v
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ nd)) (f:=fun j =>
    p ((h^i) ((h^(d-j)) (u (chern a j x))))) (by
      intro j hj hn
      simp only [Finset.mem_range] at hj hn
      change p (((h^i)*(h^(d-j))) _) = _
      rw [← pow_add,norm _ (by omega),if_neg (by omega)])]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  change p (((h^i)*(h^(d-j))) _) = a (n-j) (chern a j x)
  rw [← pow_add,show i+(d-j) = r+(n-j) by omega,high]

#print axioms test_equation
end

section
variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]
    [QuasiCompact p] (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r) (m : ℤ)

abbrev coeffs (r : ℕ) :=
  chern (fun i => momAt m B l (r+i))

include c

/-- 係数群や相対次元を固定せず、全ての高次の関係を得る。 -/
theorem euler_above {d : ℕ} (hd : r < d) (x : CH X m) :
    equation (pullB B m) (c₁ B m l) (fun i => momAt m B l (r+i)) d x = 0 := by
  have := source_noetherian p B
  apply Projective.ext B l c m
  intro i hi
  rw [map_zero,map_zero]
  exact test_equation (pullB B m) (c₁ B m l) (sendAt m B) (fun i => momAt m B l (r+i))
    (c.projection B.qp m) (fun _ _ => rfl) d i hi (by omega) x

/-- 射影束上の Euler 関係。右から作用させるため、係数の順序も固定する。 -/
theorem euler (x : CH X m) :
    ∑ j ∈ Finset.range (r+2),
      (c₁ B m l ^ (r+1-j)) (pullB B m (coeffs B l m r j x)) = 0 :=
  euler_above B l c m (Nat.lt_succ_self r) x

theorem rank {n : ℕ} (hn : r+1 < n) : coeffs B l m r n = 0 := by
  have := source_noetherian p B
  obtain _ | d := n
  · omega
  apply DFunLike.ext
  intro x
  have v := euler_above B l c m (d:=d+1) (by omega) x
  rw [equation_succ,euler_above B l c m (by omega),map_zero,zero_add] at v
  apply Fiber.pull_injective B l c m
  exact v.trans (map_zero _).symm

omit [QuasiCompact p] in
theorem segre_inverse :
    PowerSeries.mk (coeffs B l m r) *
      PowerSeries.mk (fun i => momAt m B l (r+i)) = 1 := by
  have := source_noetherian p B
  let a := fun i => momAt m B l (r+i)
  have ha : a 0 = 1 := DFunLike.ext _ _ (normalized_at m B l c.fibers).2
  have e : PowerSeries.mk (coeffs B l m r) = (PowerSeries.mk a).invOfUnit 1 := by
    ext j : 1
    rw [coeff_mk]
    rfl
  rw [e]
  exact invOfUnit_mul _ _ (constant _ ha)

#print axioms euler_above
#print axioms euler
#print axioms rank
#print axioms segre_inverse
end

section
variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]
    [QuasiCompact p] (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    (c : Fiber.Charts p B.f (frames l) 5)

include c

theorem rank_six : rankSix (coeffs B l 0 5) = coeffs B l 0 5 := by
  funext j
  unfold rankSix
  by_cases hj : j = 0
  · rw [if_pos hj,hj]
    exact (chern_zero (fun i => momAt 0 B l (5+i))
      (DFunLike.ext _ _ (normalized_at 0 B l c.fibers).2)).symm
  rw [if_neg hj]
  split
  · rfl
  · exact (rank B l c 0 (by omega)).symm

/-- 相対次元 5 の射影束から T06 の EulerSix を直接構成する。 -/
theorem euler_six : EulerSix B l (coeffs B l 0 5) := by
  unfold EulerSix
  rw [rank_six B l c]
  exact euler B l c 0

theorem relation_six : ProjectiveRelation (coeffs B l 0 5) (pullB B 0)
    (sendAt 0 B) (c₁ B 0 l) := by
  have := source_noetherian p B
  exact ⟨(normalized_at 0 B l c.fibers).1,(normalized_at 0 B l c.fibers).2,
    euler_six B l c⟩

theorem quotient_six : quotientChern (coeffs B l 0 5) = fun i => momAt 0 B l (5+i) := by
  funext i
  exact DFunLike.ext _ _ fun x => (Work.T06.segre _ _ _ _ (relation_six B l c) i x).symm

#print axioms rank_six
#print axioms euler_six
#print axioms relation_six
#print axioms quotient_six
end

end Projective
end H4.Stacks433.EulerGeometry
end
