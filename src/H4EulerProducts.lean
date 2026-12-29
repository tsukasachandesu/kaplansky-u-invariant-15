import H4EulerClasses
import H4TwoKernel

/-!
# 射影閉包による切断の対称性と代表の取り替え

各因子で Euler 式を使い、任意の順序の切断を三成分とも計算する。
重み 2 と 5 の全ての積を二つと七つにまとめ、重み 2 の代表を
根の式に取り替えるときに必要な重み 5 と 8 の補正を明示する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
open H4.Generic.IncidenceChart H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Stacks433.B.TwoGeneration H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Euler
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
local notation "X" => Gr.fiber


open scoped IsMulCommutative

section
variable {R : Type} [CommRing R] (a : ℕ → R)

def factorTriple (i : ℕ) : R × R × R := (a i,firstPolynomial a i,secondPolynomial 6 a i)

def cutTriple (l : List ℕ) : R × R × R :=
  l.foldl (fun x i => convolution (factorTriple a i) x) (1,0,0)

private theorem interchange (x y z : R × R × R) :
    convolution x (convolution y z) = convolution y (convolution x z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [convolution] <;> ring

theorem cutTriple_perm {l m : List ℕ} (h : l.Perm m) : cutTriple a l = cutTriple a m := by
  let step := fun x i => convolution (factorTriple a i) x
  suffices ∀ x, l.foldl step x = m.foldl step x from this _
  induction h with
  | nil => exact fun _ => rfl
  | cons i _ ih => exact fun x => ih (step x i)
  | swap i j l =>
    intro x
    simp only [List.foldl_cons,step]
    rw [interchange]
  | trans _ _ h g => exact fun x => (h x).trans (g x)

end

theorem actual_product (i : ℕ) (x : momentRing × momentRing × momentRing) :
    actual.op i (readTriple x) = readTriple (convolution (factorTriple moments i) x) := by
  simp only [readTriple,convolution,factorTriple,map_add,read_product,first_value,second_value]
  rfl

/-- 係数を法 8 に保ち、切断塔そのものの一次項と二次項を計算する。 -/
theorem corrected_value (l : List ℕ) :
    Cuts.correctedWord l = readTriple (cutTriple moments l) := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [tower [] (by simp)]
    exact start_value
  | append_singleton l i ih =>
    have e : Cuts.correctedWord (l ++ [i]) = actual.op i (Cuts.correctedWord l) := by
      rw [Cuts.correctedWord,Cuts.tower,List.foldl_append]
      exact (one_step (Cuts.tower l) i).symm
    rw [e,ih,actual_product,cutTriple,cutTriple,List.foldl_append]
    rfl

theorem corrected_perm {l m : List ℕ} (h : l.Perm m) :
    Cuts.correctedWord l = Cuts.correctedWord m := by
  rw [corrected_value,corrected_value,cutTriple_perm moments h]

private theorem member (l : List ℕ) (p : ∀ i ∈ l, 0 < i) : l ∈ compositions l.sum := by
  induction l with
  | nil => simp [compositions]
  | cons i l ih =>
    have hi := p i (by simp)
    have h := ih (fun j hj => p j (List.mem_cons_of_mem _ hj))
    cases i with
    | zero => omega
    | succ j =>
      rw [List.sum_cons,Nat.add_comm,show l.sum+(j+1) = l.sum+j+1 by omega,compositions,
        List.mem_flatMap]
      refine ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,?_,rfl⟩⟩
      rwa [Nat.add_sub_cancel]

private theorem partitions (n : ℕ) (s : List (List ℕ))
    (valid : ∀ l ∈ s, l.sum = n ∧ ∀ i ∈ l, 0 < i)
    (cover : ∀ l ∈ compositions n, l.insertionSort (· ≤ ·) ∈ s) :
    Cuts.products n = AddSubgroup.closure (Cuts.correctedWord '' {l | l ∈ s}) := by
  apply congrArg AddSubgroup.closure
  apply Set.ext
  intro x
  constructor
  · rintro ⟨l,rfl,pos,rfl⟩
    exact ⟨_,cover l (member l pos),corrected_perm (List.perm_insertionSort (· ≤ ·) l)⟩
  rintro ⟨l,hl,rfl⟩
  exact ⟨l,(valid l hl).1,(valid l hl).2,rfl⟩

theorem two_products : Cuts.products 2 = Cuts.twoCuts := by
  rw [partitions 2 [[1,1],[2]] (by decide) (by decide +kernel)]
  simp [Cuts.twoCuts,Set.ofPred_or,Set.image_insert_eq]

theorem seven_products : Cuts.products 5 = Cuts.sevenCuts :=
  partitions 5 fiveLists (by decide) (by decide +kernel)

theorem all_five {w : Carrier X} (h : w ∈ Cuts.products 5) :
    ρ₂ w.2.1 ∈ Eight.span.map (reduce 2) := by
  let pr : Carrier X →+ CH X 2 :=
    ρ₂.comp ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
  suffices Cuts.sevenCuts ≤ (Eight.span.map (reduce 2)).comap pr from
    this (seven_products ▸ h)
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨l,hl,rfl⟩
  exact seven_span l hl

#print axioms corrected_value
#print axioms corrected_perm
#print axioms two_products
#print axioms seven_products
#print axioms all_five

/- 代表を取り替えるときの差を、同じ切断塔から作る。 -/
section
variable {A : Type} [AddCommGroup A] (C : List ℕ → A) (v : A → A)

def pairTail : A :=
  (2 : ℤ) • C [1,1,3] + C [1,4] - (4 : ℤ) • C [2,3] + (3 : ℤ) • C [5] -
    v (C [1,1,6] + C [1,3,4] + C [2,6])

def squareTail : A :=
  (6 : ℤ) • (C [1,1,3] - C [1,2,2]) +
    v ((9 : ℤ) • (C [1,1,3,3] - (2 : ℤ) • C [1,2,2,3] + C [2,2,2,2]))

private def shift (x : A × A × A) : A × A × A :=
  (0,(-2 : ℤ) • x.1,(-2 : ℤ) • x.2.1)

end

section
variable {R : Type} [CommRing R] (a : ℕ → R) (h0 : a 0 = 1) (h8 : (8 : R) = 0)
include h0 h8

private theorem pair_polynomial :
    (a 2,firstNewton a,newtonQ a) =
      cutTriple a [2] + shift (pairTail (cutTriple a) shift) := by
  rw [← linear_two a,← quadratic_two a h0 h8]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [shift,pairTail,cutTriple,List.foldl_cons,List.foldl_nil,
      factorTriple,convolution,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,
      y2,dy2,z2] <;> ring

private theorem square_polynomial :
    (a 1^2,2*a 1^5,a 1^8) =
      cutTriple a [1,1] + shift (squareTail (cutTriple a) shift) := by
  have e : (a 1^2,2*a 1^5,a 1^8) =
      convolution (a 1,a 1^4,4*a 1^7) (a 1,a 1^4,4*a 1^7) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [convolution]
    · ring
    · ring
    · linear_combination -(a 1)^8 * h8
  rw [e,← linear_one a,← quadratic_one a h0 h8]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [shift,squareTail,cutTriple,List.foldl_cons,List.foldl_nil,
      factorTriple,convolution,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,
      y1,dy1]
  · ring
  · ring
  · linear_combination -(a 1*z1 a) * h8
end

private def readCoeffs : momentRing × momentRing × momentRing →+ Carrier X :=
  AddMonoidHom.mk' readTriple (by intros; simp [readTriple])

private theorem read_shift (x : momentRing × momentRing × momentRing) :
    readCoeffs (shift x) = fiberGroup.v (readCoeffs x) := by
  change readTriple (shift x) = (0,(-2 : ℤ) • readMoment x.1,(-2 : ℤ) • readMoment x.2.1)
  simp only [readTriple,shift,map_zsmul,map_zero]

private theorem read_cut (l : List ℕ) :
    readCoeffs (cutTriple moments l) = Cuts.correctedWord l := (corrected_value l).symm

theorem pair_change :
    lifted rootOperators IAS.model_qp [2] =
      Cuts.correctedWord [2] + fiberGroup.v (pairTail Cuts.correctedWord fiberGroup.v) := by
  rw [lift_pair]
  change readCoeffs _ = _
  rw [pair_polynomial moments moments_zero char_eight]
  simp only [pairTail,map_add,map_sub,map_zsmul,read_shift,read_cut]

theorem square_change :
    lifted rootOperators IAS.model_qp [1,1] =
      Cuts.correctedWord [1,1] + fiberGroup.v (squareTail Cuts.correctedWord fiberGroup.v) := by
  rw [lift_square]
  change readCoeffs _ = _
  rw [square_polynomial moments moments_zero char_eight]
  simp only [squareTail,map_add,map_sub,map_zsmul,read_shift,read_cut]

#check pair_change
#print axioms pair_change
#check square_change
#print axioms square_change

/- v, v² を含む切断塔の全体を、二つと七つと二十の積で表す。 -/

abbrev vMap : Carrier X →+ Carrier X := fiberGroup.v.toAddMonoidHom

def tailGroup : AddSubgroup (Carrier X) := Cuts.sevenCuts ⊔ Cuts.twentyCuts.map vMap

private theorem tails :
    pairTail Cuts.correctedWord fiberGroup.v ∈ tailGroup ∧
    squareTail Cuts.correctedWord fiberGroup.v ∈ tailGroup := by
  have s (l) (hl : l ∈ fiveLists) : Cuts.correctedWord l ∈ tailGroup :=
    AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨l,hl,rfl⟩)
  have t (l) (hl : l ∈ Eight.columns) : Cuts.correctedWord l ∈ Cuts.twentyCuts :=
    AddSubgroup.subset_closure ⟨l,List.mem_cons_of_mem _ hl,rfl⟩
  have w {x} (h : x ∈ Cuts.twentyCuts) : fiberGroup.v x ∈ tailGroup :=
    AddSubgroup.mem_sup_right ⟨x,h,rfl⟩
  constructor
  · refine tailGroup.sub_mem (tailGroup.add_mem (tailGroup.sub_mem (tailGroup.add_mem
      (tailGroup.zsmul_mem (s _ (by decide)) _) (s _ (by decide)))
      (tailGroup.zsmul_mem (s _ (by decide)) _)) (tailGroup.zsmul_mem (s _ (by decide)) _)) (w ?_)
    exact Cuts.twentyCuts.add_mem (Cuts.twentyCuts.add_mem (t _ (by decide)) (t _ (by decide)))
      (t _ (by decide))
  refine tailGroup.add_mem (tailGroup.zsmul_mem (tailGroup.sub_mem (s _ (by decide))
    (s _ (by decide))) _) (w ?_)
  exact Cuts.twentyCuts.zsmul_mem (Cuts.twentyCuts.add_mem (Cuts.twentyCuts.sub_mem
    (t _ (by decide)) (Cuts.twentyCuts.zsmul_mem (t _ (by decide)) _)) (t _ (by decide))) _

private theorem translate {A : Type} [AddCommGroup A] (N : AddSubgroup A)
    (x y u v : A) (hu : u ∈ N) (hv : v ∈ N) :
    AddSubgroup.closure {x,y} ⊔ N = AddSubgroup.closure {x+u,y+v} ⊔ N := by
  have e (S : AddSubgroup A) (h : N ≤ S) :
      AddSubgroup.closure {x,y} ≤ S ↔ AddSubgroup.closure {x+u,y+v} ≤ S := by
    simp only [AddSubgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact and_congr (S.add_mem_cancel_right (h hu)).symm (S.add_mem_cancel_right (h hv)).symm
  exact le_antisymm (sup_le ((e _ le_sup_right).mpr le_sup_left) le_sup_right)
    (sup_le ((e _ le_sup_right).mp le_sup_left) le_sup_right)

private theorem twice_eight :
    ((Cuts.products 8).map vMap).map vMap = (Cuts.twentyCuts.map vMap).map vMap := by
  let z : CH X 8 →+ Carrier X := AddMonoidHom.mk' (fun x => (0,0,(4 : ℤ) • x))
    (by intros; simp only [Prod.mk_add_mk,zero_add,Prod.mk.injEq,true_and]; abel)
  have e : vMap.comp vMap = z.comp (reduction fiberTerms).red :=
    AddMonoidHom.ext (fun x => Truncated.square x)
  rw [AddSubgroup.map_map,AddSubgroup.map_map,e,← AddSubgroup.map_map,← AddSubgroup.map_map,
    Cuts.onto,show Cuts.twentyCuts.map (reduction fiberTerms).red = chow X 8 from Eight.twenty_onto]
  rfl

/-- 全順序の切断塔を使っても、重み 2, 5, 8 の積と v で作る部分群は変わらない。
    重み 2 の二つは共通模型への制限を計算済みの代表に取り替えられる。 -/
theorem finite_products :
    Cuts.products 2 ⊔ (Cuts.products 5 ⊔ (Cuts.products 8).map vMap).map vMap =
      AddSubgroup.closure {lifted rootOperators IAS.model_qp [2],
        lifted rootOperators IAS.model_qp [1,1]} ⊔ tailGroup.map vMap := by
  have t : (Cuts.products 5 ⊔ (Cuts.products 8).map vMap).map vMap = tailGroup.map vMap := by
    rw [tailGroup,seven_products,AddSubgroup.map_sup,AddSubgroup.map_sup,twice_eight]
  rw [two_products,t,pair_change,square_change]
  exact translate _ _ _ _ _ ⟨_,tails.1,rfl⟩ ⟨_,tails.2,rfl⟩

#check finite_products
#print axioms finite_products

/-- 共通模型の三合同式で使う有限個の代表が張る部分群。 -/
def representatives : AddSubgroup (Carrier X) :=
  AddSubgroup.closure {lifted rootOperators IAS.model_qp [2],
    lifted rootOperators IAS.model_qp [1,1]} ⊔ tailGroup.map vMap

theorem representatives_le : representatives ≤ (fiberGroup.M 2).toAddSubgroup := by
  rw [representatives,← finite_products]
  refine sup_le (Cuts.products_mem 2) (AddSubgroup.map_le_iff_le_comap.mpr ?_)
  apply sup_le
  · exact fun _ h => fiberGroup.v_mem 2 (Cuts.products_mem 5 h)
  rintro _ ⟨z,hz,rfl⟩
  exact fiberGroup.v_mem 2 (fiberGroup.v_mem 5 (Cuts.products_mem 8 hz))

/-- 任意の源から得た補正類も、4 倍するとこの有限個の代表だけで書ける。 -/
theorem four_mem {x : Carrier X} (hx : x ∈ fiberGroup.M 2) :
    (4 : ℤ) • x ∈ representatives := by
  obtain ⟨_,y,hy,z,hz,u,hu,_,e⟩ := Cuts.four_coordinates x.1
    ((reduction fiberTerms).red_mem 2 hx) x.2.1 (small_linear_mem 2 hx)
    x.2.2 (small_quadratic_mem 2 hx)
  have h : representatives = Cuts.twoCuts ⊔ tailGroup.map vMap := by
    rw [representatives,← finite_products,two_products,seven_products,tailGroup,
      AddSubgroup.map_sup,AddSubgroup.map_sup,twice_eight]
  rw [h,show (4 : ℤ) • x = _ from e]
  apply AddSubgroup.add_mem
  · exact AddSubgroup.mem_sup_left (Cuts.twoCuts.zsmul_mem hy _)
  exact AddSubgroup.mem_sup_right ⟨_,tailGroup.add_mem
      (AddSubgroup.mem_sup_left (Cuts.sevenCuts.zsmul_mem hz (-2 : ℤ)))
      (AddSubgroup.mem_sup_right ⟨u,hu,rfl⟩),rfl⟩

#check representatives_le
#print axioms representatives_le
#check four_mem
#print axioms four_mem

end H4.Stacks433.Two.Euler
end
