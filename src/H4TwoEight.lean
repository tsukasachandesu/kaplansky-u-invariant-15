import H4TwoIntegral

/-! # 一般ファイバーの余次元 8 の整数関係

階数 6 の逆級数の第 7 係数に Q₁ を掛けた式と第 8 係数の式を使う。
第 8 行で別扱いの Q₈ を残し、Q₁⁸ と Q₁⁶Q₂ を整数係数で消去する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two.Eight
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
local notation "X" => Gr.fiber
local notation "V₆" => Work.T05.OnFiber.chern Work.T05.OnFiber.Projective.sixChern
local notation "e₀" => prime 0 (genericPoint X)

def columns : List (List ℕ) :=
  [[1,7],[2,6],[3,5],[4,4],
   [1,1,6],[1,2,5],[1,3,4],[2,2,4],[2,3,3],
   [1,1,1,5],[1,1,2,4],[1,1,3,3],[1,2,2,3],[2,2,2,2],
   [1,1,1,1,4],[1,1,1,2,3],[1,1,2,2,2],[1,1,1,1,1,3],[1,1,1,1,2,2]]

theorem columns_safe : ∀ l ∈ columns, Safe l := by decide +kernel

def span : AddSubgroup (CH X 0) := AddSubgroup.closure (fiberWord '' {l | l ∈ columns})
def long : List ℕ := [1,1,1,1,1,1,2]

private theorem perm {l m : List ℕ} (h : l.Perm m) : outer Q e₀ l = outer Q e₀ m := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (Q i) ih
  | swap i j l => exact quotient_commute j i (outer Q e₀ l)
  | trans _ _ h g => exact h.trans g

private theorem as_word (l : List ℕ) (h : ∀ i ∈ l, 0 < i) : outer Q e₀ l = fiberWord l := by
  rw [fiberWord,apply_outer _ _ h]
  exact perm (List.reverse_perm _).symm

private theorem column_mem {l : List ℕ} (hl : l ∈ columns) : fiberWord l ∈ span :=
  AddSubgroup.subset_closure ⟨l,hl,rfl⟩

/-- 逆級数の符号を整数係数で保つ。 -/
private theorem expansion (x : CH X 0) (n : ℕ) :
    rankSix V₆ n x = ((compositions n).map fun l =>
      (-1 : ℤ)^l.length • outer Q x l).sum := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [rankSix_zero,compositions,outer]
    | succ n =>
      have blocks (k : ℕ) (g : ℕ → List (List ℕ)) (f : List ℕ → CH X 0) :
          (((List.range k).flatMap g).map f).sum =
            ∑ j ∈ Finset.range k, ((g j).map f).sum := by
        induction k with
        | zero => simp
        | succ k h =>
          simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
            List.append_nil,List.map_append,List.sum_append,h,Finset.sum_range_succ]
      have eq := eq_neg_of_add_eq_zero_left (inverse_coeff V₆ (n+1) (by omega) x)
      rw [eq,← Finset.sum_neg_distrib,compositions,blocks]
      apply Finset.sum_congr rfl
      intro j _
      change (-Q (j+1)) (rankSix V₆ (n+1-(j+1)) x) = _
      rw [show n+1-(j+1) = n-j by omega,ih _ (by omega),AddMonoidHom.map_list_sum,
        List.map_map,List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro l _
      change -(Q (j+1) ((-1 : ℤ)^l.length • outer Q x l)) =
        (-1 : ℤ)^(l.length+1) • Q (j+1) (outer Q x l)
      rw [map_zsmul,pow_succ,mul_neg_one,neg_zsmul]

private def term (p : ℕ × List ℕ) := (-1 : ℤ)^p.1 • outer Q e₀ p.2
private def remaining (n : ℕ) (t : List ℕ) :=
  ((compositions n).map fun l => (l.length,(l ++ t).insertionSort (· ≤ ·))).filter
    fun p => decide (p.2 ∉ columns)

private theorem discarded (s : List (ℕ × List ℕ)) :
    (s.map term).sum - ((s.filter fun p => decide (p.2 ∉ columns)).map term).sum ∈ span := by
  induction s with
  | nil => simp
  | cons a s ih =>
    by_cases ha : a.2 ∈ columns
    · have pos : ∀ l ∈ columns, ∀ i ∈ l, 0 < i := by decide
      have mem : term a ∈ span := by
        rw [term,as_word _ (pos _ ha)]
        exact span.zsmul_mem (column_mem ha) _
      simpa [List.filter_cons,ha,add_sub_assoc] using span.add_mem mem ih
    · simpa [List.filter_cons,ha] using ih

private theorem relation (n : ℕ) (hn : 6 < n) (t : List ℕ) :
    ((remaining n t).map term).sum ∈ span := by
  let s := (compositions n).map fun l => (l.length,(l ++ t).insertionSort (· ≤ ·))
  have eq := expansion (outer Q e₀ t) n
  rw [rankSix,if_neg (by omega),if_neg (by omega),AddMonoidHom.zero_apply] at eq
  have zero : (s.map term).sum = 0 := by
    unfold s
    rw [List.map_map]
    refine Eq.trans ?_ eq.symm
    apply congrArg List.sum
    apply List.map_congr_left
    intro l _
    change (-1 : ℤ)^l.length • outer Q e₀ ((l ++ t).insertionSort (· ≤ ·)) = _
    rw [perm (List.perm_insertionSort (· ≤ ·) (l ++ t)),outer,List.foldr_append]
    rfl
  have h := discarded s
  rw [zero,zero_sub] at h
  exact span.neg_mem_iff.mp h

/-- 二つの関係式の和で長さ 8 の項を消す。整数による除算は要らない。 -/
theorem rank_relations :
    fiberWord long + fiberWord [8] ∈ span ∧
    fiberWord c8 + (6 : ℤ) • fiberWord [8] ∈ span := by
  have r := relation 7 (by decide) [1]
  have s := relation 8 (by decide) []
  have r' : remaining 7 [1] = [(7,c8),(6,long),(6,long),(6,long),(6,long),(6,long),(6,long)] :=
    by decide +kernel
  have s' : remaining 8 [] = [(8,c8),(7,long),(7,long),(7,long),(7,long),(7,long),(7,long),
      (7,long),(1,[8])] := by decide +kernel
  rw [r'] at r
  rw [s'] at s
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,term,
    as_word c8 (by decide),as_word long (by decide),as_word [8] (by decide),
    show (-1:ℤ)^8 = 1 by decide,show (-1:ℤ)^7 = -1 by decide,
    show (-1:ℤ)^6 = 1 by decide,pow_one,one_smul,neg_smul] at r s
  have h : fiberWord long + fiberWord [8] ∈ span := by
    convert span.neg_mem (span.add_mem r s) using 1
    abel
  refine ⟨h,?_⟩
  convert span.sub_mem (span.zsmul_mem h (6 : ℤ)) r using 1
  abel

/-- 第 8 列を加えた二十個の積が整数 Chow 群を生成する。 -/
theorem degree_eight :
    degree X 0 8 = AddSubgroup.closure (fiberWord '' {l | l ∈ [8] :: columns}) := by
  let N := AddSubgroup.closure (fiberWord '' {l | l ∈ [8] :: columns})
  have le : span ≤ N := AddSubgroup.closure_mono (Set.image_mono
    (fun _ h => List.mem_cons_of_mem _ h))
  have q : fiberWord [8] ∈ N := AddSubgroup.subset_closure ⟨[8],by simp,rfl⟩
  have a : fiberWord long ∈ N := by
    simpa using N.sub_mem (le rank_relations.1) q
  have b : fiberWord c8 ∈ N := by
    simpa using N.sub_mem (le rank_relations.2) (N.zsmul_mem q (6 : ℤ))
  have valid : ∀ l ∈ [8] :: columns, l.sum = 8 ∧ (∀ i ∈ l, 0 < i) := by decide
  refine le_antisymm ((Work.T05.OnFiber.Projective.six_generated 8).trans ?_) ?_
  · apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change Word Q 8 x at hx
    obtain ⟨l,hl,rfl⟩ := word_composition hx
    have all : ∀ m ∈ compositions 8, m.insertionSort (· ≤ ·) ∈ c8 :: long :: [8] :: columns :=
      by decide +kernel
    have sorted := all l hl
    rw [← perm (List.perm_insertionSort (· ≤ ·) l)]
    rcases List.mem_cons.mp sorted with e | h
    · rw [e,as_word c8 (by decide)]
      exact b
    rcases List.mem_cons.mp h with e | h
    · rw [e,as_word long (by decide)]
      exact a
    rw [as_word _ (valid _ h).2]
    exact AddSubgroup.subset_closure ⟨_,h,rfl⟩
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨l,hl,rfl⟩
  obtain ⟨wt,pos⟩ := valid l hl
  have hw := word_list l pos
  rw [wt] at hw
  exact CommonField.Eighth.Sweeps.word_degree
    (fun j _ _ => Work.T05.Weight.shift_mem Work.T05.OnFiber.uniform
      Work.T05.OnFiber.Projective.sixChern j) hw

/-- 三つ目の成分を補正群の具体的な二十個の積から取れる。 -/
theorem twenty_onto :
    (AddSubgroup.closure (Cuts.correctedWord '' {l | l ∈ [8] :: columns})).map
      (reduction fiberTerms).red = chow X 8 := by
  have valid : ∀ l ∈ [8] :: columns, l.sum = 8 ∧ (∀ i ∈ l, 0 < i) := by decide
  apply le_antisymm
  · apply AddSubgroup.map_le_iff_le_comap.mpr
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨l,hl,rfl⟩
    obtain ⟨wt,pos⟩ := valid l hl
    have h := (Cuts.correctedWord_spec l pos).1
    rw [wt] at h
    exact (reduction fiberTerms).red_mem 8 h
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Gr.chow_onto 8 ha
  have h := CommonField.Eighth.Sweeps.restrict_degree hx
  rw [degree_eight] at h
  suffices AddSubgroup.closure (fiberWord '' {l | l ∈ [8] :: columns}) ≤
      ((AddSubgroup.closure (Cuts.correctedWord '' {l | l ∈ [8] :: columns})).map
        (reduction fiberTerms).red).comap (reduce 8) from this h
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨l,hl,rfl⟩
  exact ⟨_,AddSubgroup.subset_closure ⟨l,hl,rfl⟩,(Cuts.correctedWord_spec l (valid _ hl).2).2⟩

/-- 七つの Cartan 多項式は、一般ファイバー自身で第 8 列を法 2 で使わずに表せる。 -/
theorem cartan_in_span : ∀ l ∈ fiveLists,
    reduce 2 (((cartan l).map fiberWord).sum) ∈ span.map (reduce 2) := by
  let N := span.map (reduce 2)
  have c : reduce 2 (fiberWord c8) ∈ N := by
    refine ⟨_,rank_relations.2,?_⟩
    rw [map_add,map_zsmul,show (6 : ℤ) = 3*2 by decide,mul_smul,multiple_zero,smul_zero,add_zero]
  have classify : ∀ l ∈ fiveLists,
      (∀ m ∈ cartan l, m = long ∨ m = c8 ∨ m ∈ columns) ∧
      ((cartan l).filter (· == long) = [] ∨ (cartan l).filter (· == long) =
        [long,long,long,long]) := by decide +kernel
  intro l hl
  obtain ⟨valid,h⟩ := classify l hl
  let f := fun m => reduce 2 (fiberWord m)
  have keep (s : List (List ℕ)) (hs : ∀ m ∈ s, m = long ∨ m = c8 ∨ m ∈ columns) :
      (s.map f).sum - ((s.filter (· == long)).map f).sum ∈ N := by
    induction s with
    | nil => simp
    | cons a s ih =>
      have k := ih fun m hm => hs _ (List.mem_cons_of_mem _ hm)
      by_cases ha : a = long
      · simpa [ha] using k
      have mem : f a ∈ N := by
        rcases (hs a (by simp)).resolve_left ha with rfl | h
        · exact c
        · exact ⟨_,column_mem h,rfl⟩
      simpa [List.filter_cons,ha,add_sub_assoc] using N.add_mem mem k
  have hz : (((cartan l).filter (· == long)).map f).sum = 0 := by
    have two : f long + f long = 0 := by rw [← two_zsmul]; exact multiple_zero 2 _
    rcases h with h|h
    · rw [h]; rfl
    · simp only [h,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,two]
  have k := keep _ valid
  rw [hz,sub_zero] at k
  rw [AddMonoidHom.map_list_sum,List.map_map]
  exact k

#check rank_relations
#check degree_eight
#check twenty_onto
#check cartan_in_span
#print axioms columns_safe
#print axioms rank_relations
#print axioms degree_eight
#print axioms twenty_onto
#print axioms cartan_in_span
end H4.Stacks433.Two.Eight
end
