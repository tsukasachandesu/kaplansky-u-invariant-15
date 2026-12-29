import H4TwoCommute
import H4TwoUnit

/-! # 一因子の一次補正から全ての積の一次補正を計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Work.T10 H4.Work.T10.Family
open H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Stacks433.A3 H4.Stacks433.B
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Work.T05.Weight
open H4.Work.T09 H4.Work.T17 H4.CommonField H4.CommonField.Eighth
open H4.CommonField.Eighth.Sweeps H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

local notation "π₀" => IAS.genericMap Gr.π
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber :=
  H4.Generic.Cycles.Diagonal.noeth (IAS.genericMap Gr.π)


variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} {U : ℕ → AddMonoid.End G}

section
variable {A : Type*} [CommRing A]

private theorem eval_cons (q : ℕ → A) (i : ℕ) (l : List ℕ) :
    evaluate q (deriv (i :: l)) =
      evaluate q (deltaQ i) * (l.map q).prod + q i * evaluate q (deriv l) := by
  have right (p : List (List ℕ)) :
      evaluate q (p.map fun m => m ++ l) = evaluate q p * (l.map q).prod := by
    induction p with
    | nil => simp [evaluate]
    | cons m t ht =>
      simp only [evaluate,List.map_cons,List.sum_cons,List.map_append,
        List.prod_append,add_mul] at ht ⊢
      rw [ht]
  have left (p : List (List ℕ)) :
      evaluate q (p.map (i :: ·)) = q i * evaluate q p := by
    induction p with
    | nil => simp [evaluate]
    | cons m t ht =>
      simp only [evaluate,List.map_cons,List.sum_cons,List.prod_cons,mul_add] at ht ⊢
      rw [ht]
  have split (v w : List (List ℕ)) :
      evaluate q (v ++ w) = evaluate q v + evaluate q w := by simp [evaluate]
  rw [deriv,split,right,left]

/-- 先に作用する因子を先頭に書く記法での積の公式。 -/
theorem eval_append (q : ℕ → A) (l : List ℕ) (i : ℕ) :
    evaluate q (deriv (l ++ [i])) =
      q i * evaluate q (deriv l) + evaluate q (deltaQ i) * (l.map q).prod := by
  induction l with
  | nil =>
    rw [List.nil_append,eval_cons]
    simp [deriv,evaluate]
  | cons j l ih =>
    rw [List.cons_append,eval_cons,eval_cons,ih,List.map_append,List.prod_append]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring

theorem sorted_eval (q : ℕ → A) (l : List ℕ) :
    evaluate q (cartan l) = evaluate q (deriv l) := by
  rw [cartan,evaluate,evaluate,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  exact ((List.perm_insertionSort (· ≤ ·) m).map q).prod_eq

end

section

/-- 五つの一次作用について、基本類への作用だけを指定する。 -/
def FirstOnUnit (a : Operators fiberTerms Q) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ 5 →
    onTwo (a.linear i) (reduce 2 (prime 0 (genericPoint Gr.fiber))) =
      ((deltaQ i).map fun m => reduce 2 (fiberWord m)).sum

/-- 作用を入れ替えるのは総重み 5 以下の商束の積の上だけ。 -/
def Slide (a : Operators fiberTerms Q) : Prop :=
  ∀ {n x}, Word Q n x → ∀ i j : ℕ, 0 < i → 0 < j → n+j+i ≤ 5 →
    onTwo (a.linear i) (ordinary j (reduce 2 x)) =
      ordinary j (onTwo (a.linear i) (reduce 2 x))

private theorem fiber_append (l : List ℕ) (i : ℕ) (hi : 0 < i) :
    fiberWord (l ++ [i]) = Q i (fiberWord l) := append_factor _ l i hi _

theorem word_list (l : List ℕ) (pos : ∀ i ∈ l, 0 < i) : Word Q l.sum (fiberWord l) := by
  induction l using List.reverseRecOn with
  | nil => exact Word.unit
  | append_singleton l i ih =>
    have p := pos i (by simp)
    rw [List.sum_append,List.sum_singleton,fiber_append _ _ p]
    exact Word.mul i p (ih fun j hj => pos j (by simp [hj]))

variable {A : Type*} [CommRing A] {q : ℕ → A} {v : A →+ CH Gr.fiber 2}
    {a : Operators fiberTerms Q} (b : Action q v) (u : FirstOnUnit a) (move : Slide a)
include b u

private theorem linear_at_unit (i : ℕ) (hi : 0 < i) (bd : i ≤ 5) :
    onTwo (a.linear i) (reduce 2 (fiberWord [])) = v (evaluate q (deltaQ i)) := by
  have weights : ∀ i : Fin 6, ∀ t ∈ deltaQ i.val, t.sum ≤ 8 ∧ (∀ j ∈ t, 0 < j) := by
    decide +kernel
  change onTwo (a.linear i) (reduce 2 (prime 0 (genericPoint Gr.fiber))) = _
  rw [u i hi bd,evaluate,AddMonoidHom.map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l hl
  obtain ⟨wt,p⟩ := weights ⟨i,by omega⟩ l hl
  exact b.value l p wt

include move

theorem linear_word (i : ℕ) (hi : 0 < i) (l : List ℕ) (pos : ∀ j ∈ l, 0 < j)
    (bd : l.sum+i ≤ 5) :
    onTwo (a.linear i) (reduce 2 (fiberWord l)) =
      v (evaluate q (deltaQ i) * (l.map q).prod) := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.map_nil,List.prod_nil,mul_one]
    exact linear_at_unit b u i hi (by simpa using bd)
  | append_singleton l j ih =>
    have hj := pos j (by simp)
    have p : ∀ k ∈ l, 0 < k := fun k hk => pos k (by simp [hk])
    rw [List.sum_append,List.sum_singleton] at bd
    rw [fiber_append l j hj,← ordinary_reduce,move (word_list l p) i j hi hj bd,
      ih p (by omega),b.mul j hj (by omega),List.map_append,List.prod_append,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    congr 1
    ring

variable (qp : H4.LM.QuasiProjective π₀)

/-- 一因子の一次項と通常の作用の交換から、重み 5 以下の全ての積に拡張する。 -/
theorem lift_derivative (l : List ℕ) (pos : ∀ i ∈ l, 0 < i) (bd : l.sum ≤ 5) :
    ρ₂ (lifted a qp l).2.1 = v (evaluate q (deriv l)) := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [unit_zero]
    simp [deriv,evaluate]
  | append_singleton l i ih =>
    have hi := pos i (by simp)
    have p : ∀ j ∈ l, 0 < j := fun j hj => pos j (by simp [hj])
    rw [List.sum_append,List.sum_singleton] at bd
    have h := (lifted_mem a qp l l.sum (index_weight l p) (by omega)).2
    have e : lifted a qp (l ++ [i]) = a.op i (lifted a qp l) := append_factor a.op l i hi _
    rw [e,eval_append]
    change ρ₂ (mod8End (Q i) (lifted a qp l).2.1 + a.linear i (lifted a qp l).1) = _
    rw [h,map_add,← onTwo_residue,← onTwo_residue,residue_reduce,ih p (by omega),
      linear_word b u move i hi l p bd,map_add]
    exact congrArg (· + v (evaluate q (deltaQ i) * (l.map q).prod))
      (b.mul i hi (by omega) (evaluate q (deriv l)))

include qp in
theorem cartan_of_factors (res : RestrictsTwo U)
    (r : Resolution π₀) (f : ModTwo fiberTerms r 5) :
    CartanFive U (operation 5 r f) := by
  intro l hl
  have w : ∀ t ∈ fiveLists, t.sum = 5 ∧ (∀ i ∈ t, 0 < i) := by decide
  have m : ∀ t ∈ fiveLists, ∀ k ∈ cartan t, k.sum = 8 ∧ (∀ i ∈ k, 0 < i) := by decide +kernel
  obtain ⟨wt,pos⟩ := w l hl
  obtain ⟨hx,ex⟩ := lifted_mem a qp l 5 ((index_weight l pos).trans wt) (by decide)
  have h := on_corrected fiberTerms 5 (operation 5 r f) (operation_source 5 r f)
    (x:=lifted a qp l) hx
  rw [ex,residue_reduce] at h
  rw [h,lift_derivative b u move qp l pos wt.le,← sorted_eval,evaluate,
    AddMonoidHom.map_list_sum,List.map_map,sumTop]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  obtain ⟨wk,pk⟩ := m l hl k hk
  exact (b.value k pk wk.le).symm.trans (res.value k pk wk.le).symm

end

/-- 射影閉包から得た交換性で、積の表示に使う可換環と実現写像を作る。 -/
theorem five_of_factors (a : Operators fiberTerms Q) (qp : H4.LM.QuasiProjective π₀)
    (s : Sweeps.Step U S) (e : EvenReads S.moments.tests)
    (r : Resolution π₀) (f : ModTwo fiberTerms r 5)
    (res : RestrictsTwo U)
    (u : FirstOnUnit a) (move : Slide a) :
    ∀ x, Word Q 5 x → operation 5 r f (reduce 2 x) ∈ fiveImage (readTests _ e) := by
  obtain ⟨A,inst,q,v,b⟩ := commutes_two.action
  letI : CommRing A := inst
  have w : Realizes q v := fun l h p => b.value l p (by omega)
  have rank := rank_of_realization q v w fun l hl p =>
    (b.value l p hl.le).symm.trans (res.value l p hl.le).symm
  intro x hx
  obtain ⟨l,hl,h⟩ := five_mod_words q v w x hx
  rw [h,cartan_of_factors b u move qp res r f l hl]
  exact cartan_mem s e rank l hl

#print axioms lift_derivative
#print axioms cartan_of_factors
#print axioms five_of_factors
end H4.Stacks433.Two
end
