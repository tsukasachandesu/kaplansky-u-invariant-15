import H4EulerGroundEight
import H4EulerTarget
import H4EulerRows

/-!
# 共通複素模型での六列公式

試験束上での比較を経ず、任意の試験表に対して同じ六列から第八冪を読む。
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

open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
open H4.Generic.Cycles.Frame H4.Work.T09 H4.Work.T09.Direct H4.Work.T17
open H4.Stacks433.Two H4.Stacks433.Two.Euler H4.Stacks433.Two.Universal
open H4.Work.FlagProbe.Plane H4.LM.Truncated
attribute [local instance] integral_model model_noetherian
open H4.Work.T09.GrNumbers H4.Work.T09.Seed H4.Work.T05.Weight
open H4.Stacks433.Two.Ground.Split

section
variable {A : Type} [AddCommGroup A] (a : ℕ → AddMonoid.End A)

theorem sum_apply (x : A) : eighthSum a x =
    (a 1^5) (a 3 x) + (a 1^3) (a 5 x) + (a 1^1) (a 7 x) +
      (2 : ℤ) • ((a 1^4) (a 4 x) + (a 1^2) (a 6 x) + (a 1^0) (a 8 x)) := by
  rw [eighthSum,two_mul,← two_zsmul,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,
    pow_one,pow_zero,AddMonoid.End.one_apply]
  rfl

theorem pure_list (k : ℕ) : applyList a (List.replicate k 0) = a 1 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,applyList,ih,pow_succ]

theorem column_list (comm : ∀ i j, Commute (a i) (a j)) (k i : ℕ) :
    applyList a (List.replicate k 0 ++ [i]) = a 1 ^ k * a (i+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,applyList,ih,pow_succ,mul_assoc,
      (comm (i+1) 1).eq,mul_assoc]
end

variable (τ : Symmetric.F →+* ℂ)
local notation "g" => H4.CommonField.root τ

theorem actual_word (l : List ℕ) :
    targetWord τ l = applyList (Ground.Q g) l (basePoint g) := by
  rw [← Universal.specialize_word,listWord,Ground.specialize_list,specialize_unit]


theorem word_reduced (l : List ℕ) :
    reduce 8 (targetWord τ l) = applyList (q₈ g) l (reduce 8 (basePoint g)) := by
  rw [actual_word]
  generalize basePoint g = x
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change reduce 8 (applyList (Ground.Q g) l (Ground.Q g (i+1) x)) =
      applyList (q₈ g) l (q₈ g (i+1) (reduce 8 x))
    rw [ih,q₈_reduce]

theorem actual_column (k i : ℕ) :
    reduce 8 (targetWord τ (List.replicate k 0 ++ [i])) =
      (q₈ g 1 ^ k) (q₈ g (i+1) (reduce 8 (basePoint g))) := by
  have h : ∀ r s, Commute (q₈ g r) (q₈ g s) := by
    rw [q₈_eq]
    exact quotientAt_commute g 8
  rw [word_reduced,column_list _ h]
  rfl

#print axioms actual_word
#print axioms actual_column

theorem target_eighth :
    let v := fun j => reduce 8 (targetWord τ (factors j))
    reduce 8 (targetWord τ (List.replicate 8 0)) =
      v 19 + v 15 + v 9 + (2 : ℤ) • (v 17 + v 12 + v 8) := by
  let w := fun k i => reduce 8 (targetWord τ (List.replicate k 0 ++ [i]))
  change _ = w 5 2 + w 3 4 + w 1 6 + (2 : ℤ) • (w 4 3 + w 2 5 + w 0 7)
  dsimp only [w]
  simp only [actual_column]
  rw [word_reduced,pure_list,closed_eighth]
  exact sum_apply (q₈ g) _

variable {τ} (b : Direct.Tests (Target τ))

/-- 直交関係の検出に試験束の族を仮定しない。 -/
theorem read_eighth (i : Fin 20) :
    readWord b i (List.replicate 8 0) = entry b i 19 + entry b i 15 + entry b i 9 +
      2 * (entry b i 17 + entry b i 12 + entry b i 8) := by
  rw [readWord,target_eighth,map_add,map_add,map_add,map_zsmul,map_add,map_add,
    two_zsmul,two_mul]
  rfl

#print axioms target_eighth
#print axioms read_eighth

section
variable {A : Type} [AddCommGroup A] (a : ℕ → AddMonoid.End A)
    (h : ∀ i j, Commute (a i) (a j))

include h in
theorem append_two (k i j : ℕ) :
    applyList a (List.replicate k 0 ++ [i,j]) = a 1^k * a (i+1) * a (j+1) := by
  induction k with
  | zero =>
    rw [List.replicate_zero,List.nil_append,applyList,applyList,applyList,one_mul,
      pow_zero,one_mul,(h _ _).eq]
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,applyList,ih,pow_succ,mul_assoc _ (a (j+1)),
      (h (j+1) 1).eq,← mul_assoc, mul_assoc (a 1^k) (a (i+1)),(h (i+1) 1).eq,← mul_assoc (a 1^k)]

include h in
theorem column_six (orth : 2*a 6 - 2*a 1*a 5 + 2*a 2*a 4 - a 3^2 = 0) (x : A) :
    applyList a [0,0,2,2] x = (2 : ℤ) •
      (applyList a [0,0,5] x - applyList a [0,0,0,4] x + applyList a [0,0,1,3] x) := by
  let t k l := applyList a (List.replicate k 0 ++ l)
  change t 2 [2,2] x = (2 : ℤ) • (t 2 [5] x - t 3 [4] x + t 2 [1,3] x)
  dsimp only [t]
  rw [append_two _ h,column_list _ h,column_list _ h,append_two _ h]
  have e : a 1^2 * a 3 * a 3 =
      (2 : ℤ) • (a 1^2 * a 6 - a 1^3 * a 5 + a 1^2 * a 2 * a 4) := by
    rw [mul_assoc,← pow_two,← sub_eq_zero.mp orth,two_zsmul]
    noncomm_ring
  rw [show 2+1=3 by decide,e,AddMonoidHom.smul_apply,AddMonoidHom.add_apply,AddMonoidHom.sub_apply]
end

theorem target_double :
    reduce 8 (targetWord τ [0,0,2,2]) = (2 : ℤ) •
      (reduce 8 (targetWord τ [0,0,5]) - reduce 8 (targetWord τ [0,0,0,4]) +
        reduce 8 (targetWord τ [0,0,1,3])) := by
  simp only [word_reduced,q₈_eq]
  exact column_six _ (quotientAt_commute g 8) (orthogonal_six g 8) _

theorem read_double_all (i : Fin 20) :
    readWord b i [0,0,2,2] = (2 : ℤ) • (entry b i 12 - entry b i 15 + entry b i 16) := by
  rw [readWord,target_double,map_zsmul,map_add,map_sub]
  rfl

#print axioms target_double
#print axioms read_double_all

end H4.Stacks433.Eighth.ComplexModel
end
