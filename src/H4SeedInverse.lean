import H4SeedChain
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# 初期体上の六次の全 Chern 作用素

OGrSmoothChern/Kaplansky/ChowOperators.lean の逆級数の構成を
H4 のサイクル商に移す。作用素の可換性は仮定しない。
対応する幾何学的入力は、後半の各段の Euler 等式が
この逆級数の作用素で成り立つことである。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 PowerSeries
namespace H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.LM.Corrected
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {P X : Scheme.{0}} {p : P ⟶ Spec (.of K₀)} {D : Planes p}
    {s : Stage X P} {ρ : CH P 0 →+ CH X 0} {U Q : Op P} {n : ℕ}

/-- 各段で既に証明された次数の移動を取り出す。 -/
theorem Chain.gradedAt (a : Chain D U Q n s ρ) (j : I) (hj : j.val < n)
    (d : ℕ) (x : CH P 0) (hx : x ∈ degree P 0 d) :
    action U Q j x ∈ degree P 0 (d + codim j) := by
  induction a with
  | start => omega
  | step i prev cut r ih =>
    by_cases e : j = i
    · subst j
      exact cut.homogeneous d x hx rfl
    · exact ih (by have := mt Fin.ext e; omega)

/-- 正次数では U₁,…,U₆ のみを使う。 -/
def rankSix (U : Op P) : Op P := fun i =>
  if i = 0 then AddMonoidHom.id _ else if i ≤ 6 then U i else 0

def totalSix (U : Op P) : PowerSeries (AddMonoid.End (CH P 0)) :=
  PowerSeries.mk (rankSix U)

def quotientChern (U : Op P) : Op P :=
  fun i => (PowerSeries.coeff (R := AddMonoid.End (CH P 0)) i) ((totalSix U).invOfUnit 1)

theorem rankSix_zero (U : Op P) (x : CH P 0) : rankSix U 0 x = x := rfl

theorem rankSix_seven (U : Op P) (x : CH P 0) : rankSix U 7 x = 0 := rfl

theorem constant_six (U : Op P) : constantCoeff (totalSix U) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,totalSix,coeff_mk]
  rfl

theorem quotient_zero (U : Op P) : quotientChern U 0 = AddMonoidHom.id _ := by
  change (PowerSeries.coeff 0 ((totalSix U).invOfUnit 1) : AddMonoid.End (CH P 0)) = 1
  rw [coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.constantCoeff_invOfUnit (totalSix U) 1

theorem inverse_coeff (U : Op P) (i : ℕ) (hi : 0 < i) (x : CH P 0) :
    rankSix U i x + ∑ j ∈ Finset.range i,
      quotientChern U (j+1) (rankSix U (i-(j+1)) x) = 0 := by
  have e := congrArg (coeff i) (invOfUnit_mul (totalSix U) 1 (constant_six U))
  rw [coeff_mul,coeff_one,if_neg hi.ne',Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ'] at e
  rw [add_comm]
  let ev : AddMonoid.End (CH P 0) →+ CH P 0 :=
    ⟨⟨fun f => f x,rfl⟩,fun _ _ => rfl⟩
  have f := congrArg ev e
  rw [map_add,map_sum,map_zero] at f
  simp only [totalSix,coeff_mk,Nat.sub_zero] at f
  change (∑ j ∈ Finset.range i, quotientChern U (j+1) (rankSix U (i-(j+1)) x)) +
    quotientChern U 0 (rankSix U i x) = 0 at f
  rw [quotient_zero] at f
  exact f

theorem Chain.quotient_whitney (a : Chain D (rankSix U) (quotientChern U) 15 s ρ) :
    Whitney (rankSix U) (quotientChern U) where
  coeff := inverse_coeff U
  graded := by
    intro i d x hx
    by_cases hi : i = 0
    · subst i; exact hx
    by_cases le : i ≤ 6
    · let j : I := ⟨6-i,by omega⟩
      have h := a.gradedAt j j.isLt d x hx
      have hj : j.val < 6 := by dsimp [j]; omega
      have e : codim j = i := by rw [codim,if_pos hj]; dsimp [j]; omega
      rwa [action,if_pos hj,e] at h
    · rw [rankSix,if_neg hi,if_neg le]
      exact AddSubgroup.zero_mem _

/-- 初めの六つの作用素から商束側の生成を得る。 -/
theorem Chain.quotient_generation [IsIntegral P]
    (a : Chain D (rankSix U) (quotientChern U) 15 s ρ) (d : ℕ) :
    degree P 0 d ≤ words (quotientChern U) d :=
  a.generation a.quotient_whitney d

#print axioms Chain.quotient_generation
end H4.Generic.Cycles.Diagonal
end
