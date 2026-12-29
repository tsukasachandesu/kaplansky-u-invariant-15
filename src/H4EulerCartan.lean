import H4EulerRankEight

/-!
# 七分割の一次補正を共通複素模型上の三つの式にする

余次元 8 の整数像が偶数なので、一般ファイバーでの法 2 の等式を
共通模型に移すと法 4 の等式になる。計算はすべて法 8 の群の中で行う。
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
open H4.LM.Corrected
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
variable (τ : Symmetric.F →+* ℂ)

abbrev twice : CH Gr.fiber 8 →+ CH (Target τ) 8 := (2 : ℤ) • fromGeneric τ 8

theorem twice_apply (x : CH Gr.fiber 8) :
    twice τ x = (2 : ℤ) • fromGeneric τ 8 x := rfl

/-- 法 2 の代表を自由に取り替えて法 4 の計算に使える。 -/
theorem twice_lift {x : CH Gr.fiber 8} (hx : x ∈ chow Gr.fiber 8)
    {z : CH Gr.fiber 0} (hz : z ∈ degree Gr.fiber 0 8) (e : ρ₂ x = reduce 2 z) :
    twice τ x = twice τ (reduce 8 z) := by
  obtain ⟨y,hy,rfl⟩ := Gr.chow_onto 8 hx
  rw [AddMonoidHom.comp_apply,ρ₂,B.residue_reduce] at e
  have deg := AddSubgroup.sub_mem _ (Sweeps.restrict_degree hy) hz
  obtain ⟨u,hu,eq⟩ := (reduce_exact_degree OnFiber.uniform 2 _ deg).mp (by rw [map_sub,e,sub_self])
  obtain ⟨v,_,ev⟩ := degree_half τ (by decide) hu
  apply sub_eq_zero.mp
  change twice τ (reduce 8 (Gr.restrictCH y)) -
    twice τ (reduce 8 z) = 0
  rw [← map_sub,← map_sub,twice_apply,eq,
    reduce_specialize,map_zsmul,ev,map_zsmul,map_zsmul,← mul_smul,← mul_smul,
    show (2 : ℤ) * 2 * 2 = 8 by decide,multiple_zero]

theorem eight_degree (l : List ℕ) (h : (indices l).sum + (indices l).length = 8) :
    fiberWord l ∈ degree Gr.fiber 0 8 := by
  have a := Sweeps.restrict_degree (listWord_degree U (indices l))
  rw [restrict_word,h] at a
  exact a

def doubledWord (l : List ℕ) : CH (Target τ) 8 :=
  (2 : ℤ) • reduce 8 (targetWord τ (indices l))

theorem double_twice (l : List ℕ) (h : (indices l).sum + (indices l).length = 8) :
    doubledWord τ l + doubledWord τ l = 0 := by
  obtain ⟨z,_,e⟩ := degree_half τ (by decide) (eight_degree l h)
  rw [doubledWord,← target_fiber,reduce_specialize,e,map_zsmul,← two_zsmul,← mul_smul,
    ← mul_smul,show (2 : ℤ) * 2 * 2 = 8 by decide,multiple_zero]

theorem double_zero (l : List ℕ) (h : 4 ∣ Direct.scale (indices l)) :
    doubledWord τ l = 0 := by
  rw [doubledWord,← map_zsmul]
  exact term_zero τ _ _ _ (show 2 * 4 ∣ 2 * Direct.scale (indices l) from mul_dvd_mul_left 2 h)

theorem twice_cartan (l : List ℕ) (hl : l ∈ fiveLists) :
    twice τ (Cuts.correctedWord l).2.1 = ((cartan l).map (doubledWord τ)).sum := by
  have valid : ∀ w ∈ fiveLists, w.sum = 5 ∧ (∀ i ∈ w, 0 < i) ∧
      (∀ m ∈ cartan w, (indices m).sum + (indices m).length = 8) := by decide +kernel
  obtain ⟨wt,pos,all⟩ := valid l hl
  have m := (Cuts.correctedWord_spec l pos).1
  rw [wt] at m
  have z : ((cartan l).map fiberWord).sum ∈ degree Gr.fiber 0 8 := by
    apply list_sum_mem
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact eight_degree w (all w hw)
  rw [twice_lift τ (Two.small_linear_mem 5 m) z (by
    rw [seven_cuts l hl,AddMonoidHom.map_list_sum,List.map_map]; rfl)]

  simp only [AddMonoidHom.map_list_sum,List.map_map,Function.comp_def,
    twice_apply,target_fiber]
  rfl


private def cancel : List (List ℕ) → List (List ℕ)
  | [] => []
  | m :: rest =>
    let t := cancel rest
    if 4 ∣ Direct.scale (indices m) then t else
      if m ∈ t then t.erase m else m :: t

private theorem cancel_sum (s : List (List ℕ))
    (all : ∀ m ∈ s, (indices m).sum + (indices m).length = 8) :
    (s.map (doubledWord τ)).sum = ((cancel s).map (doubledWord τ)).sum := by
  induction s with
  | nil => rfl
  | cons m s ih =>
    rw [List.map_cons,List.sum_cons,ih (fun w hw => all w (List.mem_cons_of_mem _ hw)),cancel]
    by_cases d : 4 ∣ Direct.scale (indices m)
    · rw [if_pos d,double_zero τ _ d,zero_add]
    rw [if_neg d]
    by_cases h : m ∈ cancel s
    · have e := ((List.perm_cons_erase h).map (doubledWord τ)).sum_eq
      rw [if_pos h,e,List.map_cons,List.sum_cons,← add_assoc,
        double_twice τ m (all _ List.mem_cons_self),zero_add]
    rw [if_neg h,List.map_cons,List.sum_cons]

/-- 七つの積で使う三つの和。ここでの添字は Chern 次数そのもの。 -/
def shortCartan (l : List ℕ) : List (List ℕ) :=
  if l = [5] ∨ l = [1,4] then [[1,7],[1,1,1,5],[1,1,6]]
  else if l = [1,1,3] ∨ l = [1,1,1,2] then [[1,1,1,5],[1,1,1,1,1,3],[1,1,1,1,4]]
  else if l = [1,1,1,1,1] then [c8]
  else []

theorem short_table (l : List ℕ) (hl : l ∈ fiveLists) :
    twice τ (Cuts.correctedWord l).2.1 = ((shortCartan l).map (doubledWord τ)).sum := by
  have valid : ∀ w ∈ fiveLists,
      (∀ m ∈ cartan w, (indices m).sum + (indices m).length = 8) ∧
      (cancel (cartan w)).Perm (shortCartan w) := by decide +kernel
  rw [twice_cartan τ _ hl,cancel_sum τ _ (valid _ hl).1]
  exact ((valid _ hl).2.map _).sum_eq

#print axioms twice_lift
#print axioms twice_cartan
#print axioms short_table

end H4.Stacks433.Eighth.ComplexModel
end
