import H4TwoJoin
import H4TwoPartitions
import H4TwoFirst
import H4TwoSecond

/-! # 二つの商束の補正多項式から TwoTests と FiveTest へ -/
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

open H4.Work.T09.Direct (column_degree)

def classQ (U : ℕ → AddMonoid.End G) : Carrier Gr.fiber :=
  (GrNumbers.toFiber (grWord U 0), GrNumbers.toFiber (firstQ U), GrNumbers.toFiber (secondQ U))

def classSquare (U : ℕ → AddMonoid.End G) : Carrier Gr.fiber :=
  (GrNumbers.toFiber (grWord U 1), GrNumbers.toFiber (firstSquare U),
    GrNumbers.toFiber (secondSquare U))

/-- 二つの生成元の補正多項式は、どちらも法 2 と法 8 の二式を同時に満たす。 -/
theorem generators (s : Sweeps.Step U S) (e : EvenReads S.moments.tests) :
    classQ U ∈ twoGroup (readTests _ e) ∧ classSquare U ∈ twoGroup (readTests _ e) :=
  ⟨⟨_,column_degree grGrading U 0,_,firstQ_degree U,_,secondQ_degree U,rfl,
      firstQ_test s e,secondQ_test s e⟩,
    ⟨_,column_degree grGrading U 1,_,firstSquare_degree U,_,secondSquare_degree U,rfl,
      firstSquare_test s e,secondSquare_test s e⟩⟩

theorem twoTests (s : Sweeps.Step U S) (e : EvenReads S.moments.tests)
    (r : Resolution π₀) (short : ShortTest fiberTerms r 2) (f : ModTwo fiberTerms r 5)
    (tail : ∀ x, Word Q 5 x → operation 5 r f (reduce 2 x) ∈ fiveImage (readTests _ e))
    (q : Matches τ q2 (classQ U)) (sq : Matches τ q11 (classSquare U)) :
    TwoTests (readTests _ e) baseTerms ∧ FiveTest (readTests _ e) baseTerms :=
  tests_of_matches e r short f tail q sq (generators s e).1 (generators s e).2

#print axioms generators
#print axioms twoTests

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

/-- 根を x + t x⁴ に移したときの Qᵢ の一次係数を法 2 で書いたもの。
    内側のリストは一つの積の各因子の次数。 -/
def deltaQ : ℕ → List (List ℕ)
  | 1 => [[1,1,1,1]]
  | 2 => [[5],[2,3],[1,1,1,2],[1,2,2],[1,1,3],[1,4]]
  | 3 => [[3,3],[1,5],[1,2,3],[1,1,1,3],[1,1,4]]
  | 4 => [[7],[3,4],[1,1,1,4],[1,1,5],[1,6],[1,2,4]]
  | 5 => [[1,7],[1,2,5],[1,1,1,5],[1,1,6],[3,5]]
  | _ => []

/-- 各因子を一度ずつ置き換える積の公式。 -/
def deriv : List ℕ → List (List ℕ)
  | [] => []
  | i :: l => ((deltaQ i).map fun m => m ++ l) ++ ((deriv l).map (i :: ·))

def cartan (l : List ℕ) : List (List ℕ) :=
  (deriv l).map fun v => v.insertionSort (· ≤ ·)

def sumTop (U : ℕ → AddMonoid.End G) (v : List (List ℕ)) : CH Gr.fiber 2 :=
  (v.map (topWord U)).sum

def fiveLists : List (List ℕ) :=
  [[5],[1,4],[2,3],[1,1,3],[1,2,2],[1,1,1,2],[1,1,1,1,1]]

def c8 : List ℕ := [1,1,1,1,1,1,1,1]

/-- c⋅[z⁷] (1 + c z + Q₂ z² + ⋯)⁻¹ で c⁸ 以外に残る法 2 の項。 -/
def rankTerms : List (List ℕ) := [[1,7],[1,2,2,3],[1,1,3,3],[1,1,1,5],[1,1,1,1,1,3]]

private def toggle (m : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [m]
  | n :: t => if m = n then t else n :: toggle m t

private def cancel : List (List ℕ) → List (List ℕ)
  | [] => []
  | m :: l => toggle m (cancel l)

private theorem top_twice (m : List ℕ) : topWord U m + topWord U m = 0 := by
  unfold topWord
  rw [← map_add,reduce_exact]
  exact ⟨_,(two_zsmul _).symm⟩

private theorem sum_cons (m : List ℕ) (l : List (List ℕ)) :
    sumTop U (m :: l) = topWord U m + sumTop U l := by simp [sumTop]

private theorem sum_toggle (m : List ℕ) (l : List (List ℕ)) :
    sumTop U (toggle m l) = topWord U m + sumTop U l := by
  induction l with
  | nil => simp [toggle,sumTop]
  | cons n t ih =>
    rw [toggle,sum_cons]
    split
    · subst n
      rw [← add_assoc,top_twice,zero_add]
    · rw [sum_cons,ih,add_left_comm]

private theorem sum_cancel (l : List (List ℕ)) : sumTop U (cancel l) = sumTop U l := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [cancel,sum_toggle,ih,sum_cons]

private theorem sum_mem {N : AddSubgroup (CH Gr.fiber 2)} (l : List (List ℕ))
    (h : ∀ m ∈ l, topWord U m ∈ N) : sumTop U l ∈ N := by
  induction l with
  | nil => simp [sumTop]
  | cons m l ih =>
    rw [sum_cons]
    exact N.add_mem (h m (by simp)) (ih fun n hn => h n (List.mem_cons_of_mem _ hn))


/-- 全 Chern 級数の逆を非可換のまま展開する。先頭は一番外側の作用。 -/
def compositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.range (n+1)).flatMap fun j =>
      (compositions (n-j)).map ((j+1) :: ·)
termination_by n => n
decreasing_by omega

private theorem block_sum {A B : Type*} [AddCommMonoid B]
    (g : ℕ → List A) (f : A → B) (n : ℕ) :
    (((List.range n).flatMap g).map f).sum =
      ∑ j ∈ Finset.range n, ((g j).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_append,List.sum_append,ih,Finset.sum_range_succ]

def outer {P : Scheme.{0}} (c : Op P) (x : CH P 0) (l : List ℕ) :=
  l.foldr (fun i y => c i y) x

open H4.Generic in
/-- 法 2 での逆級数の係数。環構造も交換性も使わない。 -/
theorem inverse_mod_two {P : Scheme.{0}} (V : Op P) (x : CH P 0)
    (n : ℕ) (f : CH P 0 →+ CH P 2) :
    f (rankSix V n x) =
      ((compositions n).map fun l => f (outer (quotientChern V) x l)).sum := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    cases n with
    | zero => simp [compositions,rankSix_zero,outer]
    | succ n =>
      let a := ∑ j ∈ Finset.range (n+1),
        quotientChern V (j+1) (rankSix V (n+1-(j+1)) x)
      have h : f (rankSix V (n+1) x) + f a = 0 := by
        rw [← map_add]
        exact (congrArg f (inverse_coeff V (n+1) (by omega) x)).trans (map_zero f)
      have ht : f a + f a = 0 := by
        rw [← two_zsmul]
        exact multiple_zero 2 _
      rw [show f (rankSix V (n+1) x) = f a from add_right_cancel (h.trans ht.symm),
        compositions,block_sum]
      dsimp only [a]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show n+1-(j+1) = n-j by omega,List.map_map]
      exact ih (n-j) (by omega) (f.comp (quotientChern V (j+1)))

def sortedWithC (l : List ℕ) := (1 :: l).insertionSort (· ≤ ·)

private theorem rank_expand :
    cancel ((compositions 7).map sortedWithC) = rankTerms ++ [c8] := by decide +kernel

/-- 余次元 8 で商束の積が制限と整合すれば、c⁸ の置換は階数から従う。 -/
theorem rank_from_words (cmp : ∀ l ∈ compositions 7,
    reduce 2 (outer Q (Q 1 (prime 0 (genericPoint Gr.fiber))) l) =
      topWord U (sortedWithC l)) : topWord U c8 = sumTop U rankTerms := by
  have h := inverse_mod_two
    (H4.Work.T05.OnFiber.chern H4.Work.T05.OnFiber.Projective.sixChern)
    (Q 1 (prime 0 (genericPoint Gr.fiber))) 7 (reduce 2)
  rw [rankSix_seven,map_zero] at h
  have z : sumTop U ((compositions 7).map sortedWithC) = 0 := by
    rw [sumTop,List.map_map, h]
    apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    exact (cmp l hl).symm
  rw [← sum_cancel,rank_expand] at z
  have e : sumTop U rankTerms + topWord U c8 = 0 := by
    simpa only [sumTop,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero] using z
  exact add_right_cancel ((top_twice (U:=U) c8).trans e.symm)

#print axioms rank_from_words

private theorem rank_safe : ∀ m ∈ rankTerms, Safe m := by decide

private theorem cartan_safe :
    ∀ l ∈ fiveLists, ∀ m ∈ cancel (cartan l), m = c8 ∨ Safe m := by decide

theorem cartan_mem (s : Sweeps.Step U S) (e : EvenReads S.moments.tests)
    (rank : topWord U c8 = sumTop U rankTerms) (l : List ℕ) (hl : l ∈ fiveLists) :
    sumTop U (cartan l) ∈ fiveImage (readTests _ e) := by
  rw [← sum_cancel]
  apply sum_mem
  intro m hm
  rcases cartan_safe l hl m hm with he|h
  · rw [he,rank]
    exact sum_mem _ fun i hi => topWord_mem s e i (rank_safe i hi)
  exact topWord_mem s e m h

def fiberWord (l : List ℕ) : CH Gr.fiber 0 :=
  Direct.applyList Q (indices l) (prime 0 (genericPoint Gr.fiber))

/-- 幾何作用との比較。数値の合同条件は含まない。 -/
def CartanFive (U : ℕ → AddMonoid.End G) (op : CH Gr.fiber 2 →+ CH Gr.fiber 2) : Prop :=
  ∀ l ∈ fiveLists, op (reduce 2 (fiberWord l)) = sumTop U (cartan l)

theorem five_words (s : Sweeps.Step U S) (e : EvenReads S.moments.tests)
    (comm : FiveCommute Q) (rank : topWord U c8 = sumTop U rankTerms)
    {op : CH Gr.fiber 2 →+ CH Gr.fiber 2} (act : CartanFive U op) :
    ∀ x, Word Q 5 x → op (reduce 2 x) ∈ fiveImage (readTests _ e) := by
  have ok (l : List ℕ) (hl : l ∈ fiveLists) :
      op (reduce 2 (fiberWord l)) ∈ fiveImage (readTests _ e) := by
    rw [act l hl]
    exact cartan_mem s e rank l hl
  exact five_partitions comm (fun x => op (reduce 2 x) ∈ fiveImage (readTests _ e))
    (ok [5] (by decide)) (ok [1,4] (by decide)) (ok [2,3] (by decide))
    (ok [1,1,3] (by decide)) (ok [1,2,2] (by decide))
    (ok [1,1,1,2] (by decide)) (ok [1,1,1,1,1] (by decide))

#print axioms cartan_mem
#print axioms five_words

/-- 通常の Gr での試験束との比較と、七つの積に対する補正公式から初期条件を回収する。 -/
theorem tests_of_cartan (s : Sweeps.Step U S) (e : EvenReads S.moments.tests)
    (r : Resolution π₀) (short : ShortTest fiberTerms r 2) (f : ModTwo fiberTerms r 5)
    (comm : FiveCommute Q) (rank : topWord U c8 = sumTop U rankTerms)
    (act : CartanFive U (operation 5 r f))
    (q : Matches τ q2 (classQ U)) (sq : Matches τ q11 (classSquare U)) :
    TwoTests (readTests _ e) baseTerms ∧ FiveTest (readTests _ e) baseTerms :=
  twoTests s e r short f (five_words s e comm rank act) q sq

open H4.Work.T05.OnFiber

theorem fifteen_of_cartan (s : Sweeps.Step U S)
    (line : LineStep (chern Projective.sixChern) (fromGeneric τ 0) S)
    (r : Resolution π₀) (short : ShortTest fiberTerms r 2) (f : ModTwo fiberTerms r 5)
    (comm : FiveCommute Q) (rank : topWord U c8 = sumTop U rankTerms)
    (act : CartanFive U (operation 5 r f))
    (q : Matches τ q2 (classQ U)) (sq : Matches τ q11 (classSquare U))
    (pres : Preservation (@D5.terms @D5.allModels) S.moments.tests) :
    KaplanskyUInvariant.IsUInvariant 15 := by
  obtain ⟨h₂,h₅⟩ := tests_of_cartan s (H4.Stacks433.Eighth.even_of_line line)
    r short f comm rank act q sq
  exact H4.Stacks433.Eighth.fifteen_of_line line h₂ h₅ pres

#print axioms tests_of_cartan
#print axioms fifteen_of_cartan
end H4.Stacks433.Two
end
