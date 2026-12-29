import H4EighthModels

/-! # 一般ファイバーの余次元 2 を二つの具体的な商束の積で生成する -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T05 H4.Work.T05.OnFiber
namespace H4.Stacks433.B.TwoGeneration
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000

abbrev Q : Op Gr.fiber := quotientChern (chern Projective.sixChern)
def q2 : CH Gr.fiber 8 := reduce 8 (Q 2 (prime 0 (genericPoint Gr.fiber)))
def q11 : CH Gr.fiber 8 := reduce 8 (Q 1 (Q 1 (prime 0 (genericPoint Gr.fiber))))

theorem initial : Operators.InitialSpan Q :=
  Parity.initial_span _ Eighth.parity_six

theorem chow_five : chow Gr.fiber 5 ≤ (words Q 5).map (reduce 8) :=
  initial.2.1

theorem word_mem {n : ℕ} {x : CH Gr.fiber 0} (w : Word Q n x) :
    reduce 8 x ∈ chow Gr.fiber n := by
  have h : x ∈ degree Gr.fiber 0 n :=
    CommonField.Eighth.Sweeps.word_degree
      (fun j _ _ => Weight.shift_mem OnFiber.uniform Projective.sixChern j) w
  rw [Low.chow_eq (IAS.genericMap Gr.π)]
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨z,hz,rfl⟩

theorem q2_mem : q2 ∈ chow Gr.fiber 2 :=
  word_mem (Word.mul 2 (by decide) Word.unit)

theorem q11_mem : q11 ∈ chow Gr.fiber 2 :=
  word_mem (Word.mul 1 (by decide) (Word.mul 1 (by decide) Word.unit))

private theorem low_words {X : Scheme.{0}} [IsIntegral X] {c : Op X} {n : ℕ}
    {x : CH X 0} (h : Word c n x) :
    let z := prime 0 (genericPoint X)
    (n = 0 → x = z) ∧ (n = 1 → x = c 1 z) ∧
      (n = 2 → x = c 2 z ∨ x = c 1 (c 1 z)) := by
  induction h with
  | unit => exact ⟨fun _ => rfl,by omega,by omega⟩
  | @mul d x i hi _ ih =>
    refine ⟨by omega,?_,?_⟩
    · intro hd
      rw [ih.1 (by omega),show i = 1 by omega]
    · intro hd
      rcases (show i = 2 ∨ i = 1 by omega) with e|e
      · exact Or.inl (by rw [ih.1 (by omega),e])
      · exact Or.inr (by rw [ih.2.1 (by omega),e])

theorem two_generates (N : AddSubgroup (CH Gr.fiber 8)) (h2 : q2 ∈ N) (h11 : q11 ∈ N) :
    chow Gr.fiber 2 ≤ N := by
  refine initial.1.trans (AddSubgroup.map_le_iff_le_comap.mpr
    ((AddSubgroup.closure_le _).mpr ?_))
  intro x hx
  change Word Q 2 x at hx
  rcases (low_words hx).2.2 rfl with rfl | rfl
  · exact h2
  · exact h11

theorem chow_two : chow Gr.fiber 2 = AddSubgroup.closure {q2,q11} := by
  refine le_antisymm (two_generates _ (AddSubgroup.subset_closure (by simp))
    (AddSubgroup.subset_closure (by simp))) ((AddSubgroup.closure_le _).mpr ?_)
  intro z hz
  rcases (show z = q2 ∨ z = q11 by simpa using hz) with rfl | rfl
  · exact q2_mem
  · exact q11_mem

variable {u : Terms (IAS.genericMap Gr.π)} {r : Resolution (IAS.genericMap Gr.π)}

/-- 二つの持ち上げは解消の選択だけで存在する。 -/
theorem lifts (u : Terms (IAS.genericMap Gr.π)) (r : Resolution (IAS.genericMap Gr.π)) :
    (∃ y ∈ (corrected u).M 2, y.1 = q2) ∧ (∃ y ∈ (corrected u).M 2, y.1 = q11) := by
  have lift (z : CH Gr.fiber 8) (hz : z ∈ chow Gr.fiber 2) :
      ∃ y ∈ (corrected u).M 2, y.1 = z := by
    obtain ⟨y,hy⟩ := (reduction u).surjective r 2 ⟨z,hz⟩
    exact ⟨y.val,y.property,hy⟩
  exact ⟨lift _ q2_mem,lift _ q11_mem⟩

theorem two_of_lifts (formula : (corrected u).Formula r 2)
    (N : AddSubgroup (Carrier Gr.fiber)) (kill : (corrected u).multiples 2 ≤ N)
    (l2 : ∃ y ∈ (corrected u).M 2, y.1 = q2 ∧ y ∈ N)
    (l11 : ∃ y ∈ (corrected u).M 2, y.1 = q11 ∧ y ∈ N) :
    ((corrected u).M 2).toAddSubgroup ≤ N := by
  let C := corrected u
  let R := reduction u
  let S := (C.M 2).toAddSubgroup ⊓ N
  obtain ⟨a,ha,ea,na⟩ := l2
  obtain ⟨b,hb,eb,nb⟩ := l11
  have span := two_generates (S.map R.red) ⟨a,⟨ha,na⟩,ea⟩ ⟨b,⟨hb,nb⟩,eb⟩
  intro x hx
  obtain ⟨y,⟨hy,ny⟩,ey⟩ := span (R.red_mem _ hx)
  obtain ⟨v,hv⟩ := formula.difference R hx hy ey.symm
  rw [hv]
  exact N.add_mem ny (kill ⟨v.val,v.property,rfl⟩)

#print axioms chow_two
#print axioms chow_five
#print axioms lifts
#print axioms two_of_lifts
end H4.Stacks433.B.TwoGeneration
end
