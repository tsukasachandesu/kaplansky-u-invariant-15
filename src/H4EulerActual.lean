import H4EulerSecond
import H4TwoLeibniz
import H4EulerSixAtlas
import H4EulerDecorated
import H4TwoEight

/-! # 一般ファイバーの補正作用と七分割の Cartan 式 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
open H4.Generic.IncidenceChart H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Stacks433.B.TwoGeneration H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Euler
set_option maxRecDepth 2048
set_option synthInstance.maxHeartbeats 24000
set_option maxHeartbeats 320000

open scoped IsMulCommutative

theorem polynomial_delta {R : Type} [CommRing R] (a : ℕ → R)
    (i : ℕ) (hi : 0 < i) (bd : i ≤ 5) :
    ∃ y, firstPolynomial a i = evaluate a (deltaQ i) + 2 * y := by
  interval_cases i
  · use 3 * a 1 * a 3 - 3 * a 2 ^ 2
    norm_num [firstPolynomial,Todd.t,Todd.s3,evaluate,deltaQ,nsmul_eq_mul]
    ring
  · use -2 * a 1 * a 2 ^ 2 - 2 * a 2 * a 3 + a 1 * a 4 + a 1 ^ 2 * a 3
    norm_num [firstPolynomial,Todd.t,Todd.s3,evaluate,deltaQ,nsmul_eq_mul]
    ring
  · use -2 * a 1 * a 2 * a 3 + a 3 ^ 2 + a 6 + a 1 * a 5 + a 1 ^ 2 * a 4 - 3 * a 2 * a 4
    norm_num [firstPolynomial,Todd.t,Todd.s3,evaluate,deltaQ,nsmul_eq_mul]
    ring
  · use -2 * a 1 * a 2 * a 4 + a 3 * a 4 + a 7 + a 1 * a 6 + a 1 ^ 2 * a 5 - 3 * a 2 * a 5
    norm_num [firstPolynomial,Todd.t,Todd.s3,evaluate,deltaQ,nsmul_eq_mul]
    ring
  · use -2 * a 1 * a 2 * a 5 + a 3 * a 5 + 2 * a 8 + a 1 * a 7 + a 1 ^ 2 * a 6 - 3 * a 2 * a 6
    norm_num [firstPolynomial,Todd.t,Todd.s3,evaluate,deltaQ,nsmul_eq_mul]
    ring

def q (i : ℕ) : AddMonoid.End (CH Gr.fiber 8) := mod8End (Q i)

theorem commute_lift {P : Scheme.{0}} (a b : AddMonoid.End (CH P 0))
    (e : ∀ x, reduce 8 (a (b x)) = reduce 8 (b (a x))) : Commute (mod8End a) (mod8End b) := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := reduce_surjective 8 z
  change mod8End a (mod8End b (reduce 8 x)) = mod8End b (mod8End a (reduce 8 x))
  simp only [mod8End_reduce,e]

theorem q_comm (i j : ℕ) : Commute (q i) (q j) :=
  commute_lift (Q i) (Q j) (quotient_commute_eight i j)

def correction (i : ℕ) : AddMonoid.End (CH Gr.fiber 8) := firstPolynomial q i

theorem commute_residue {P : Scheme.{0}} (a b : AddMonoid.End (CH P 8))
    (h : Commute a b) (z : CH P 2) : onTwo a (onTwo b z) = onTwo b (onTwo a z) := by
  obtain ⟨x,rfl⟩ := reduce_surjective 2 z
  rw [← B.residue_reduce 2 (by decide) x]
  simp only [onTwo_residue]
  exact congrArg (B.residue 2 (by decide)) (DFunLike.congr_fun h.eq (reduce 8 x))

theorem slides (i j : ℕ) (z : CH Gr.fiber 2) :
    onTwo (correction i) (ordinary j z) = ordinary j (onTwo (correction i) z) :=
  commute_residue (correction i) (q j) (first_commutes q q_comm i j) z

theorem first_lift {R S : Type} [Ring R] [Ring S] (φ : R →+* S) (a : ℕ → R) (b : ℕ → S)
    (e : ∀ j, φ (a j) = b j) (i : ℕ) : φ (firstPolynomial a i) = firstPolynomial b i := by
  rw [first_map,show φ ∘ a = b from funext e]

private theorem first_eval {P : Scheme.{0}} {R : Type} [CommRing R]
    (φ : R →+* AddMonoid.End (CH P 8)) (a : ℕ → R) (b : ℕ → AddMonoid.End (CH P 8))
    (e : ∀ j, φ (a j) = b j) (i : ℕ) (x : CH P 0) :
    onTwo (firstPolynomial b i) (reduce 2 x) =
      B.residue 2 (by decide) (φ (firstPolynomial a i) (reduce 8 x)) := by
  rw [onTwo_reduce,first_lift φ a b e]

theorem on_unit (i : ℕ) (hi : 0 < i) (bd : i ≤ 5) :
    onTwo (correction i) (reduce 2 (prime 0 (genericPoint Gr.fiber))) =
      ((deltaQ i).map fun m => reduce 2 (fiberWord m)).sum := by
  let : IsMulCommutative (EulerGeometry.generated q q) := generated_comm q q q_comm q_comm q_comm
  let U := EulerGeometry.generated q q
  let a := genLeft q q
  let x := prime 0 (genericPoint Gr.fiber)
  let F : U →+ CH Gr.fiber 2 := AddMonoidHom.mk'
    (fun z : U => B.residue 2 (by decide) (z.val (reduce 8 x))) (fun u v =>
      map_add (B.residue 2 (by decide)) (u.val (reduce 8 x)) (v.val (reduce 8 x)))
  have act : Two.Action a F := by
    constructor
    · exact B.residue_reduce 2 (by decide) x
    · intro j _ _ w
      exact onTwo_residue (q j) (w.val (reduce 8 x))
  obtain ⟨y,e⟩ := polynomial_delta a i hi bd
  have even : F (2*y) = 0 := by
    rw [two_mul,map_add,← two_zsmul]
    exact multiple_zero 2 _
  have first : onTwo (correction i) (reduce 2 x) = F (firstPolynomial a i) :=
    first_eval U.subtype a q (fun _ => rfl) i x
  rw [first,e,map_add,even,add_zero,evaluate,AddMonoidHom.map_list_sum,List.map_map]
  have weights : ∀ i : Fin 6, ∀ t ∈ deltaQ i.val, t.sum ≤ 8 ∧ (∀ j ∈ t, 0 < j) := by
    decide +kernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  obtain ⟨wt,pos⟩ := weights ⟨i,by omega⟩ m hm
  exact (act.value m pos wt).symm

#print axioms on_unit
#print axioms slides

/-
## 一般ファイバーの商束の補正作用と一次 Cartan 式

六平面の射影閉包、超平面束、商束の通常作用をそのまま使う。
一次項の基本類での値と交換性はともに Euler 式の帰結である。
-/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar

theorem six_first :
    B.EulerFirst Six.space Six.line 6
      (B.residue 2 (by decide) (fundamental (chernData D5.genericModels) Six.space).2.1) :=
  source_first Six.space Six.line Six.charts D5.genericModels

theorem quotient_series (i : ℕ) : q i = EulerGeometry.series Six.space Six.line 6 i := by
  apply DFunLike.ext
  intro z
  obtain ⟨x,rfl⟩ := reduce_surjective 8 z
  exact (mod8End_reduce (Q i) x).trans (quotient_moment i x)

def actual : Operators fiberTerms Q :=
  operatorsFor Six.space Six.line Q Six.charts quotient_series

theorem actual_linear (i : ℕ) : actual.linear i = correction i := by
  unfold correction
  rw [funext quotient_series]
  exact cuts_linear Six.space Six.line Six.charts D5.genericModels i

theorem first : FirstOnUnit actual := by
  intro i hi bd
  rw [actual_linear]
  exact on_unit i hi bd

theorem slide : Slide actual := by
  intro n x _ i j _ _ _
  rw [actual_linear]
  exact slides i j _

/-- 重み 5 の全七分割。任意の源に関する偶性や核の仮定を使わない。 -/
theorem seven (l : List ℕ) (hl : l ∈ fiveLists) :
    ρ₂ (lifted actual IAS.model_qp l).2.1 =
      ((cartan l).map fun m => reduce 2 (fiberWord m)).sum := by
  obtain ⟨A,inst,a,v,h⟩ := commutes_two.action
  let : CommRing A := inst
  have w : ∀ t ∈ fiveLists, t.sum = 5 ∧ (∀ i ∈ t, 0 < i) := by decide
  have m : ∀ t ∈ fiveLists, ∀ k ∈ cartan t, k.sum = 8 ∧ (∀ i ∈ k, 0 < i) := by decide +kernel
  obtain ⟨wt,pos⟩ := w l hl
  rw [lift_derivative h first slide IAS.model_qp l pos wt.le,← sorted_eval,evaluate,
    AddMonoidHom.map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  obtain ⟨wk,pk⟩ := m l hl k hk
  exact (h.value k pk wk.le).symm

#check six_first
#print axioms six_first
#print axioms actual
#print axioms actual_linear
#print axioms first
#print axioms slide
#print axioms seven

/- ## 補正付きの切断塔と作用素の積の一致 -/

theorem actual_op (i : ℕ) :
    actual.op i = cuts Six.space Six.line (chernData D5.genericModels) (6+i) :=
  coefficients _ (Q i) (cuts_shift Six.space Six.line (chernData D5.genericModels) (6+i))
    (fun x => (cuts_head Six.space Six.line (chernData D5.genericModels) (6+i) x).trans
      (DFunLike.congr_fun (quotient_series i).symm x))

theorem one_step (c : Cuts.Stage) (i : ℕ) :
    actual.op i (Cuts.value c) = Cuts.value (Cuts.step c i) := by
  rw [actual_op]
  exact cuts_decorated Six.space c.src Six.line Six.charts D5.genericModels
    c.lines (6+i)

theorem tower (l : List ℕ) (pos : ∀ i ∈ l, 0 < i) :
    Cuts.correctedWord l = lifted actual IAS.model_qp l := by
  induction l using List.reverseRecOn with
  | nil =>
    change Work.T06.send (chernData D5.genericModels) Cuts.unit.src
      (fundamental (chernData D5.genericModels) Cuts.unit.src) = _
    exact basic (chernData D5.genericModels) Cuts.unit.src
  | append_singleton l i ih =>
    have e : Cuts.tower (l ++ [i]) = Cuts.step (Cuts.tower l) i := by
      rw [Cuts.tower,List.foldl_append]
      rfl
    have a : lifted actual IAS.model_qp (l ++ [i]) =
        actual.op i (lifted actual IAS.model_qp l) := append_factor _ _ _ (pos i (by simp)) _
    have h : Cuts.correctedWord (l ++ [i]) = actual.op i (Cuts.correctedWord l) := by
      rw [Cuts.correctedWord,e,← one_step]
      rfl
    rw [a,h,ih fun j hj => pos j (by simp [hj])]

/-- 実際の切断塔で得られる七つの一次補正で Cartan 式が成り立つ。 -/
theorem seven_cuts (l : List ℕ) (hl : l ∈ fiveLists) :
    ρ₂ (Cuts.correctedWord l).2.1 = ((cartan l).map fun m => reduce 2 (fiberWord m)).sum := by
  have p : ∀ l ∈ fiveLists, ∀ i ∈ l, 0 < i := by decide
  rw [tower _ (p l hl)]
  exact seven l hl

#print axioms one_step
#print axioms tower
#check seven_cuts
#print axioms seven_cuts

/-
## 余次元 5 の持ち上げを十九個の積に移す

実際の切断塔から得た七分割を使い、一次補正の法 2 での値を
余次元 8 の整数の積で表す。第 8 Chern 類を独立の項として使わない。
-/

theorem tangent_five :
    ρ₂ (Cuts.tangent 5).2.1 =
      reduce 2 (((deltaQ 5).map fiberWord).sum) + reduce 2 (fiberWord [8]) := by
  have e := seven_cuts [5] (by decide)
  have d : cartan [5] = deltaQ 5 := by decide
  rw [d] at e
  have h := Cuts.q5_linear
  change ρ₂ _ = ρ₂ _ + _ at h
  rw [h] at e
  have t : ∀ x : CH Gr.fiber 2, x+x = 0 := fun x => (two_zsmul x).symm.trans (multiple_zero 2 _)
  rw [AddMonoidHom.map_list_sum,List.map_map,Function.comp_def,← e,add_assoc,t,add_zero]

theorem seven_span (l : List ℕ) (hl : l ∈ fiveLists) :
    ρ₂ (Cuts.correctedWord l).2.1 ∈ Eight.span.map (reduce 2) := by
  have e := Eight.cartan_in_span l hl
  rw [AddMonoidHom.map_list_sum,List.map_map] at e
  rw [seven_cuts l hl]
  exact e

theorem span_degree : Eight.span ≤ degree Gr.fiber 0 8 := by
  rw [Eight.degree_eight]
  exact AddSubgroup.closure_mono (Set.image_mono (fun l h => List.mem_cons_of_mem _ h))

theorem five_lift (x : CH Gr.fiber 8) (hx : x ∈ chow Gr.fiber 5) :
    ∃ w ∈ fiberGroup.M 5, w.1 = x ∧
      ∃ z ∈ Eight.span, z ∈ degree Gr.fiber 0 8 ∧ ρ₂ w.2.1 = reduce 2 z := by
  let N := AddSubgroup.closure (Cuts.correctedWord '' {l | l ∈ fiveLists})
  have le : N ≤ (fiberGroup.M 5).toAddSubgroup := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨l,hl,rfl⟩
    exact (Cuts.seven l hl).1
  let pr : Carrier Gr.fiber →+ CH Gr.fiber 2 :=
    ρ₂.comp ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
  have sp : N ≤ (Eight.span.map (reduce 2)).comap pr := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨l,hl,rfl⟩
    exact seven_span l hl
  rw [← seven_onto] at hx
  obtain ⟨w,hw,e⟩ := hx
  have h : ρ₂ w.2.1 ∈ Eight.span.map (reduce 2) := sp hw
  obtain ⟨z,hz,eq⟩ := h
  exact ⟨w,le hw,e,z,hz,span_degree hz,eq.symm⟩

#print axioms tangent_five
#print axioms seven_span
#check five_lift
#print axioms five_lift

end H4.Stacks433.Two.Euler
end
