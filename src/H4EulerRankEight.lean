import H4EulerDivisibility

/-!
# 階数 6 の二つの関係で第 8 冪を簡約する

商束の全 Chern 作用から、有限階数の部分束の全 Chern 作用を復元する。
第 7 次と第 8 次の消滅を併用すると、法 8 で残る二重積は一つになる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Eighth.Quadric H4.LM
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.CommonField H4.CommonField.Eighth H4.Generic.Cycles.Frame
open H4.Work.T09 H4.Work.T09.Direct H4.Stacks433.Two H4.Stacks433.Two.Euler
open H4.LM.Truncated
open scoped IsMulCommutative
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar

section
variable {R : Type} [CommRing R] (a : ℕ → R)

def reciprocal (n : ℕ) : R := PowerSeries.coeff n ((PowerSeries.mk a).invOfUnit 1)

theorem reciprocal_zero : reciprocal a 0 = 1 := by
  rw [reciprocal,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_invOfUnit]
  rfl

theorem reciprocal_step (h : a 0 = 1) (n : ℕ) :
    reciprocal a (n+1) + ∑ j ∈ Finset.range (n+1), a (j+1) * reciprocal a (n-j) = 0 := by
  have e := congrArg (PowerSeries.coeff (n+1))
    (PowerSeries.mul_invOfUnit (PowerSeries.mk a) 1 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk,h]; rfl))
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_one,if_neg (by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ'] at e
  simp only [PowerSeries.coeff_mk,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,h,one_mul] at e
  rw [add_comm]
  exact e

end

/-- 復元された作用が部分束の Chern 作用そのものになる。 -/
theorem reciprocal_action (n : ℕ) (x : CH Gr.fiber 0) :
    opMap (reciprocal moments n) (reduce 8 x) = reduce 8 (rankSix sub n x) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [reciprocal_zero]; rfl
    | succ n =>
      let ev : momentRing →+ CH Gr.fiber 8 :=
        AddMonoidHom.mk' (fun f : momentRing => opMap f (reduce 8 x)) (fun _ _ => rfl)
      have e := congrArg ev (reciprocal_step moments moments_zero n)
      have f := congrArg (reduce 8) (inverse_coeff sub (n+1) (by omega) x)
      rw [map_add,map_sum,map_zero] at e f
      change ev (reciprocal moments (n+1)) = _
      rw [eq_neg_of_add_eq_zero_left e,eq_neg_of_add_eq_zero_left f]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      change opMap (moments (j+1)) (opMap (reciprocal moments (n-j)) (reduce 8 x)) = _
      rw [ih _ (by omega),Nat.succ_sub_succ_eq_sub]
      exact mod8End_reduce _ _

theorem reciprocal_high (n : ℕ) (hn : 6 < n) : reciprocal moments n = 0 := by
  apply Subtype.ext
  apply DFunLike.ext
  intro z
  obtain ⟨x,rfl⟩ := reduce_surjective 8 z
  change opMap (reciprocal moments n) (reduce 8 x) = 0
  rw [reciprocal_action,rankSix,if_neg (by omega),if_neg (by omega),
    AddMonoidHom.zero_apply,map_zero]


/-- 添字は第 i Chern 類に i−1 を対応させる。 -/
def eighthTerms : List (ℤ × List ℕ) :=
  [(1,[0,0,0,0,0,2]),(-2,[0,0,0,0,3]),(3,[0,0,0,4]),(15,[0,0,2,2]),(5,[0,6]),(-6,[7])]

def eighthDiscard : List (ℤ × List ℕ) :=
  [(20,[0,0,0,0,1,1]),(-36,[0,0,0,1,2]),(-32,[0,0,1,1,1]),(30,[0,0,1,3]),(-4,[0,0,5]),
   (51,[0,1,1,2]),(-22,[0,1,4]),(-22,[0,2,3]),(6,[1,1,1,1]),(-18,[1,1,3]),
   (-18,[1,2,2]),(12,[1,5]),(12,[2,4]),(6,[3,3])]

/- 第 7 次を 7c、第 8 次を 6 倍し、c⁶ Q₂ の係数を零にする。 -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem eighth_identity {R : Type} [CommRing R] (a : ℕ → R) (h : a 0 = 1) :
    polynomial a (eighthTerms ++ eighthDiscard) =
      a 1 ^ 8 + 7 * a 1 * reciprocal a 7 + 6 * reciprocal a 8 := by
  have step (n : ℕ) := eq_neg_of_add_eq_zero_left (reciprocal_step a h n)
  have d1 := step 0
  have d2 := step 1
  have d3 := step 2
  have d4 := step 3
  have d5 := step 4
  have d6 := step 5
  have d7 := step 6
  have d8 := step 7
  norm_num [Finset.sum_range_succ,reciprocal_zero] at d1 d2 d3 d4 d5 d6 d7 d8
  rw [d8,d7,d6,d5,d4,d3,d2,d1]
  norm_num [polynomial,eighthTerms,eighthDiscard,wordValue,zsmul_eq_mul]
  ring

theorem eighth_recurrence :
    moments 1 ^ 8 = polynomial moments (eighthTerms ++ eighthDiscard) := by
  rw [eighth_identity moments moments_zero,reciprocal_high 8 (by decide),
    reciprocal_high 7 (by decide),mul_zero,mul_zero,add_zero,add_zero]

/-- 無限遠での消滅を用い、20 項のうち 14 項を一括して落とす。 -/
theorem eighth_reduction (τ : Symmetric.F →+* ℂ) :
    reduce 8 (targetWord τ (List.replicate 8 0)) = reduce 8 (targetPolynomial τ eighthTerms) := by
  rw [← target_moment,← Two.Euler.power_word,eighth_recurrence,target_polynomial]
  have e := polynomial_zero τ 8 eighthDiscard (by decide)
  rw [show targetPolynomial τ (eighthTerms ++ eighthDiscard) =
      targetPolynomial τ eighthTerms + targetPolynomial τ eighthDiscard by
        rw [targetPolynomial,List.map_append,List.sum_append]; rfl,
    map_add,e,add_zero]

#print axioms reciprocal_high
#print axioms eighth_reduction

end H4.Stacks433.Eighth.ComplexModel
end
