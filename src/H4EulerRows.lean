import H4EulerObstruction

/-!
# 補正した切断積の全てを判定するのに必要な読み取り

共通模型の任意の表について、重み 2 の二つの代表と
重み 5 の七分割を併せて計算する。重み 8 の二十の積は自動的に消える。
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
open H4.Work.T09.GrNumbers H4.Work.T09.Seed H4.FlagTests
variable {τ : Symmetric.F →+* ℂ} (b : Direct.Tests (Target τ))

theorem generators_iff :
    representatives ≤ (defect b).ker ↔
      defect b (classQ U) = 0 ∧ defect b Universal.square = 0 ∧
      ∀ l ∈ fiveLists, defect b (vMap (Cuts.correctedWord l)) = 0 := by
  constructor
  · intro h
    refine ⟨h pair_in_representatives,h square_in_representatives,?_⟩
    intro l hl
    apply h
    exact AddSubgroup.mem_sup_right ⟨_,AddSubgroup.mem_sup_left
      (AddSubgroup.subset_closure ⟨l,hl,rfl⟩),rfl⟩
  rintro ⟨pair,sq,seven⟩
  rw [representatives,← pair_lifted,← square_lifted]
  apply sup_le
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ (rfl|h)
    · exact pair
    rw [Set.mem_singleton_iff.mp h]
    exact sq
  apply AddSubgroup.map_le_iff_le_comap.mpr
  apply sup_le
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨l,hl,rfl⟩
    exact seven l hl
  rintro _ ⟨x,hx,rfl⟩
  apply defect_vv
  have le : Cuts.twentyCuts ≤ (fiberGroup.M 8).toAddSubgroup := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨l,hl,rfl⟩
    have valid : ∀ w ∈ [8] :: Eight.columns, w.sum = 8 ∧ (∀ i ∈ w, 0 < i) := by decide
    obtain ⟨wt,pos⟩ := valid l hl
    have a := (Cuts.correctedWord_spec l pos).1
    rw [wt] at a
    exact a
  exact le hx

abbrev rowA : ZMod 8 := entry b 8 9 + (entry b 8 15 + entry b 8 12)
abbrev rowB : ZMod 8 := entry b 8 15 + (entry b 8 19 + entry b 8 17)
abbrev powerEntry : ZMod 8 := readWord b 8 (List.replicate 8 0)

def rowSum (l : List ℕ) : ZMod 8 :=
  if l = [5] ∨ l = [1,4] then rowA b
  else if l = [1,1,3] ∨ l = [1,1,1,2] then rowB b
  else if l = [1,1,1,1,1] then powerEntry b
  else 0

theorem read_doubled (l : List ℕ) :
    Direct.read b 8 (doubledWord τ l) = 2 * readWord b 8 (indices l) := by
  rw [doubledWord,map_zsmul,zsmul_eq_mul,Int.cast_ofNat]
  rfl

theorem read_short (l : List ℕ) :
    Direct.read b 8 (((shortCartan l).map (doubledWord τ)).sum) = 2 * rowSum b l := by
  unfold shortCartan rowSum
  split_ifs <;>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,map_zero,
      map_add,read_doubled,rowA,rowB,mul_add,mul_zero] <;> rfl

theorem read_even (i : Fin 20) (l : List ℕ) (h : 2 ∣ Direct.scale l) :
    4 * readWord b i l = 0 := by
  have v := term_zero τ 8 4 l (mul_dvd_mul_left 4 h)
  have e := congrArg (Direct.read b i) v
  rw [map_zsmul,map_zsmul,map_zero,zsmul_eq_mul,Int.cast_ofNat] at e
  exact e

theorem five_formula (l : List ℕ) (hl : l ∈ fiveLists) :
    defect b (vMap (Cuts.correctedWord l)) =
      (0,if l = [1,1,1,1,1] then -(4 * entry b 2 7) else 0,-(2 * rowSum b l)) := by
  rw [defect_five b l hl,read_short,neg_mul]
  split
  · rename_i h
    subst l
    rfl
  rename_i h
  have v : ∀ m ∈ fiveLists, m = [1,1,1,1,1] ∨ 2 ∣ Direct.scale (indices m) := by decide
  rw [read_even b 2 _ ((v l hl).resolve_left h),neg_zero]

theorem five_iff :
    (∀ l ∈ fiveLists, defect b (vMap (Cuts.correctedWord l)) = 0) ↔
      4 * entry b 2 7 = 0 ∧ 2 * rowA b = 0 ∧ 2 * rowB b = 0 ∧ 2 * powerEntry b = 0 := by
  have eq (l : List ℕ) (hl : l ∈ fiveLists) :
      defect b (vMap (Cuts.correctedWord l)) = 0 ↔
      (l = [1,1,1,1,1] → 4 * entry b 2 7 = 0) ∧ 2 * rowSum b l = 0 := by
    rw [five_formula b l hl]
    split <;> simp_all only [Prod.mk_eq_zero,neg_eq_zero,true_and,
      false_implies,forall_const]
  constructor
  · intro h
    have c := (eq _ (by decide : [1,1,1,1,1] ∈ fiveLists)).mp (h _ (by decide))
    exact ⟨c.1 rfl,((eq [5] (by decide)).mp (h _ (by decide))).2,
      ((eq [1,1,3] (by decide)).mp (h _ (by decide))).2,c.2⟩
  rintro ⟨c,u,v,w⟩ l hl
  refine (eq l hl).mpr ⟨fun _ => c,?_⟩
  unfold rowSum
  split
  · exact u
  split
  · exact v
  split
  · exact w
  exact mul_zero _

#print axioms generators_iff
#print axioms five_iff


/-- 三つの合同式を二つの代表と七分割で評価して残る六つの数値条件。 -/
def readings : Prop :=
  2 * entry b 0 1 = 0 ∧ 4 * entry b 2 7 = 0 ∧
  2 * (entry b 2 6 - entry b 2 5 + entry b 2 3 - 5 * entry b 2 2 - entry b 0 0) = 0 ∧
  powerEntry b + 4 * entry b 1 1 = 0 ∧
  2 * rowA b = 0 ∧ 2 * rowB b = 0

theorem rows_iff : representatives ≤ (defect b).ker ↔ readings b := by
  rw [generators_iff,defect_pair,defect_square,five_iff]
  simp only [Prod.mk_eq_zero,true_and,and_true]
  constructor
  · rintro ⟨p,⟨_,c,d⟩,e,f,g,_⟩
    exact ⟨(sub_eq_zero.mp c).symm.trans e,e,p,d,f,g⟩
  rintro ⟨a,e,p,d,f,g⟩
  have four : 4 * entry b 0 1 = 0 := by linear_combination 2*a
  have q : 2 * powerEntry b = 0 := by
    have h : (8 : ZMod 8) = 0 := by decide
    linear_combination 2*d - entry b 1 1*h
  exact ⟨p,⟨four,by rw [a,e,sub_zero],d⟩,e,f,g,q⟩

theorem seed_iff :
    representatives ≤ seedGroup.comap (Direct.after b (fromGeneric τ 8)) ↔ readings b := by
  rw [← rows_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => mem_seed_iff _

theorem even_of_rows (h : readings b) : EvenReads b := by
  have four : 4 * entry b 0 1 = 0 := by linear_combination 2*h.1
  have v := h.2.1
  rw [entry,readWord,Direct.read,modEight_reduce] at four v
  exact (even_iff τ b).mpr ⟨even_of_four _ four,even_of_four _ v⟩

/-- 一因子の比較が成り立つと、上の六式には別途証明を与えなくてよい。 -/
theorem step_rows {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} (s : Sweeps.Step U S) : readings S.moments.tests := by
  have w : powerEntry S.moments.tests = 4 := read_square_top s
  unfold readings rowA rowB entry
  simp only [w,read_column s]
  decide

#print axioms rows_iff
#print axioms seed_iff
#print axioms even_of_rows
#print axioms step_rows

end H4.Stacks433.Eighth.ComplexModel
end
