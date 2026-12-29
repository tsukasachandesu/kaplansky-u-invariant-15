import H4LinesTable

/-! # 任意の順序の商束の積で旗と六直線の三成分が一致する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Eighth.Quadric H4.LM
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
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

open H4.Stacks433.EulerGeometry.Lines
open H4.Stacks433.EulerGeometry.Lines.Rays
open H4.LM.Corrected
set_option maxRecDepth 4096


private def sequences : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.range (n+1)).flatMap fun j => (sequences (n-j)).map (j :: ·)
termination_by n => n
decreasing_by omega

private theorem sequence_mem (w : List ℕ) : w ∈ sequences (w.sum+w.length) := by
  induction w with
  | nil => simp [sequences]
  | cons i w ih =>
    rw [List.sum_cons,List.length_cons,show i+w.sum+(w.length+1) = w.sum+w.length+i+1 by omega,
      sequences,List.mem_flatMap]
    exact ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨w,by rwa [Nat.add_sub_cancel],rfl⟩⟩

private theorem cover (d : ℕ) (hd : d = 2 ∨ d = 5 ∨ d = 8) :
    ∀ w ∈ sequences d,
      (∃ j : Fin 20, w.insertionSort (· ≤ ·) = factors j) ∨
        w.insertionSort (· ≤ ·) ∈ otherWords := by
  rcases hd with rfl|rfl|rfl <;> decide +kernel

private theorem apply_perm {A : Type} [AddCommGroup A] (a : ℕ → AddMonoid.End A)
    (comm : ∀ i j, Commute (a i) (a j)) {w v : List ℕ} (h : w.Perm v) :
    applyList a w = applyList a v := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [applyList,applyList,ih]
  | swap i j l => simp only [applyList,mul_assoc]; rw [(comm (i+1) (j+1)).eq]
  | trans _ _ h k => exact h.trans k

theorem counted_word (d : ℕ) (w : List ℕ) :
    counted d w = surveyAt d (coefficient8 (Vieta.wordPoly w)) := by
  unfold counted
  apply congrArg (surveyAt d)
  funext a
  rw [coefficient8,Vieta.count_word,Int.cast_natCast]

private theorem from_sorted {d : ℕ} {w v : List ℕ} (h : w.Perm v)
    (hv : agrees τ d v) : agrees τ d w := by
  have e : Vieta.wordPoly w = Vieta.wordPoly v :=
    (h.map (fun i => Vieta.completePoly (i+1))).prod_eq
  have f (i : Fin 20) : readWord T₀ i w = readWord T₀ i v := by
    simp only [readWord,word_reduced,q₈_eq]
    rw [apply_perm Q₀ (quotientAt_commute g 8) h]
  unfold agrees at hv ⊢
  simp only [f,counted_word,e] at hv ⊢
  exact hv

theorem all_words (w : List ℕ) (hd : w.sum+w.length = 2 ∨ w.sum+w.length = 5 ∨
    w.sum+w.length = 8) : agrees τ (w.sum+w.length) w := by
  let l := w.insertionSort (· ≤ ·)
  have h : l.Perm w := List.perm_insertionSort (· ≤ ·) w
  apply from_sorted τ h.symm
  rw [← h.sum_eq,← h.length_eq]
  rcases cover _ hd w (sequence_mem w) with ⟨j,hj⟩ | hv
  · change l = factors j at hj
    rw [hj,(sizes j).1]
    exact table_columns τ j
  exact table_extra τ _ hv

theorem agreement (w : List ℕ) {d : ℕ} (hw : w.sum+w.length = d)
    (hd : d = 2 ∨ d = 5 ∨ d = 8) :
    readAt d (fun i => Direct.read T₀ i (reduce 8 (specializeGr τ (listWord U w)))) =
      surveyAt d (coefficient8 (readPoly d (listWord U w))) := by
  subst d
  rw [specialize_word, Rays.read_word w (by omega),← counted_word]
  exact all_words τ w hd

#check agreement
#print axioms all_words
#print axioms agreement
end H4.Stacks433.Eighth.ComplexModel
end
