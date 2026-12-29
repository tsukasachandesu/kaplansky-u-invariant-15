import H4LinesPolarWords
import H4EulerTopReadings

/-! # 二十列に現れない積に対する旗の読み取り -/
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

open H4.Stacks433.EulerGeometry
variable (τ : Symmetric.F →+* ℂ)
local notation "g" => H4.CommonField.root τ
local notation "Q₀" => quotientAt g 8
local notation "T₀" => topTests τ

private def observe (i : Fin 20) : AddMonoid.End (CH (Target τ) 8) →+ ZMod 8 :=
  (Direct.read T₀ i).comp
    (AddMonoidHom.mk' (fun f : AddMonoid.End (CH (Target τ) 8) =>
       f (reduce 8 (basePoint g))) (fun _ _ => rfl))

private theorem observe_list (i : Fin 20) (l : List ℕ) :
    readWord T₀ i l = observe τ i (applyList Q₀ l) := by
  rw [readWord,word_reduced,q₈_eq]
  rfl

private theorem read_pair (i : Fin 20) (k : ℕ) :
    readWord T₀ i (List.replicate k 0 ++ [1,1]) =
      2 * (readWord T₀ i (List.replicate (k+1) 0 ++ [2]) -
        readWord T₀ i (List.replicate k 0 ++ [3])) := by
  simp only [observe_list,append_two _ (quotientAt_commute g 8),
    column_list _ (quotientAt_commute g 8)]
  rw [Polar.pair_twos _ (orthogonal_four g 8),two_mul,map_add,map_sub,two_mul]

theorem read_one_pair : readWord T₀ 2 [0,1,1] = 0 := by
  have e : readWord T₀ 2 [0,1,1] = 2 * (entry T₀ 2 5 - entry T₀ 2 3) :=
    read_pair τ 2 1
  rw [e,top_column,top_column]
  decide

theorem read_four_pair : readWord T₀ 8 [0,0,0,0,1,1] = 0 := by
  have e : readWord T₀ 8 [0,0,0,0,1,1] = 2 * (entry T₀ 8 19 - entry T₀ 8 17) :=
    read_pair τ 8 4
  rw [e,top_column,top_column]
  decide

theorem read_threes : readWord T₀ 8 [0,0,2,2] = 0 := by
  rw [read_double_all,top_column,top_column,top_column]
  decide

theorem read_fours : readWord T₀ 8 [3,3] = 4 := by
  have twice {R : Type} [Ring R] (a : ℕ → R)
      (hu : a 0 = 1) (hc : ∀ i j, Commute (a i) (a j)) (h : Polar.alternating a 8 = 0) :
      a 4 * a 4 = (a 1*a 7 + a 3*a 5 - a 2*a 6 - a 8) +
        (a 1*a 7 + a 3*a 5 - a 2*a 6 - a 8) := by
    rw [Polar.four_four _ hu hc h,two_mul]
  have e : readWord T₀ 8 [3,3] = 2 * (entry T₀ 8 9 + entry T₀ 8 11 -
      entry T₀ 8 10 - entry T₀ 8 8) := by
    let t (k : ℕ) (l : List ℕ) := readWord T₀ 8 (List.replicate k 0 ++ l)
    change t 0 [3,3] = 2 * (t 1 [6] + t 0 [2,4] - t 0 [1,5] - t 0 [7])
    simp only [t,observe_list,append_two _ (quotientAt_commute g 8),
      column_list _ (quotientAt_commute g 8),pow_zero,one_mul,pow_one,Nat.reduceAdd]
    rw [twice _ (quotientAt_unit g 8) (quotientAt_commute g 8)
      (rank_three g 8 (by decide))]
    simp only [two_mul,map_add,map_sub]
  simp only [e,top_column]
  decide

theorem read_six_two : readWord T₀ 8 [0,0,0,0,0,0,1] = 2 := by
  have d := products_of_even _ (q₈_even g (closed_high g))
  rw [q₈_eq] at d
  have h := Polar.six_two Q₀ (quotientAt_unit g 8) (quotientAt_commute g 8)
    (fun _ => rank_three g 8) (reciprocal_rank g 8)
    (d.single 2 le_rfl) (fun i => d.double 2 i le_rfl)
  have e : readWord T₀ 8 [0,0,0,0,0,0,1] =
      -(powerEntry T₀ + entry T₀ 8 17 + entry T₀ 8 12 + entry T₀ 8 8) := by
    let t (k j : ℕ) := readWord T₀ 8 (List.replicate k 0 ++ [j])
    change t 6 1 = -(readWord T₀ 8 (List.replicate 8 0) + t 4 3 + t 2 5 + t 0 7)
    simp only [t,observe_list,column_list _ (quotientAt_commute g 8),
      pure_list,pow_zero,one_mul,Nat.reduceAdd]
    rw [h,map_neg,map_add,map_add,map_add]
  simp only [e,top_column,top_eighth]
  decide

theorem read_many (i : Fin 20) (l : List ℕ) (h : 8 ∣ scale l) :
    readWord T₀ i l = 0 := by
  have e := term_zero τ 8 1 l (by rwa [one_mul])
  rw [one_zsmul] at e
  rw [readWord,e,map_zero]

#check read_six_two
#print axioms read_one_pair
#print axioms read_four_pair
#print axioms read_threes
#print axioms read_fours
#print axioms read_six_two
#print axioms read_many
end H4.Stacks433.Eighth.ComplexModel
end
