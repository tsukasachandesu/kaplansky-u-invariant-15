import H4TwoEight
import H4TwoSmall

/-! # 一般ファイバーの還元の核と 4 倍

次数 d+3 から第一補正を持ち上げ、同じ持ち上げが第三成分に与えた
寄与を引いてから次数 d+6 を使う。解消の選択は必要ない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Corrected H4.LM.Truncated
namespace H4.Stacks433.Two.Cuts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "X" => Gr.fiber
local notation "v" => fiberGroup.v

/-- v = −2t なので 4t = −2v、4t² = v²。一つ目の持ち上げの一次項を
    補正した残差を二つ目の持ち上げに使う。 -/
private theorem tail (d : ℤ) (A B : AddSubgroup (Carrier X))
    (hA : A.map (reduction fiberTerms).red = chow X (d+3)) (hB : B.map (reduction fiberTerms).red = chow X (d+6))
    (mem : A ≤ (fiberGroup.M (d+3)).toAddSubgroup)
    (b c : CH X 8) (hb : b ∈ chow X (d+3)) (hc : c ∈ chow X (d+6)) :
    ∃ y ∈ A, ∃ z ∈ B, (0,(4 : ℤ) • b,(4 : ℤ) • c) = v ((-2 : ℤ) • y + v z) := by
  rw [← hA] at hb
  obtain ⟨y,hy,ey⟩ := hb
  have t := small_linear_mem (d+3) (mem hy)
  rw [show d+3+3 = d+6 by omega] at t
  have h := (chow X (d+6)).sub_mem hc t
  rw [← hB] at h
  obtain ⟨z,hz,ez⟩ := h
  change y.1 = b at ey
  change z.1 = c - y.2.1 at ez
  refine ⟨y,hy,z,hz,?_⟩
  rw [map_add,map_zsmul]
  change _ = (-2 : ℤ) • (0,(-2 : ℤ) • y.1,(-2 : ℤ) • y.2.1) +
    timesV X (timesV X z)
  rw [Truncated.square,ey,ez]
  simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,smul_smul,
    show (-2 : ℤ) * -2 = 4 by decide,Prod.mk.injEq,true_and]
  abel

/-- 還元の核を vM で割った群は、全ての非負次数で 4 倍が零になる。 -/
theorem kernel_four (n : ℕ) :
    ∀ x ∈ (fiberGroup.M n).toAddSubgroup ⊓ (reduction fiberTerms).red.ker,
      (4 : ℤ) • x ∈ fiberGroup.multiples n := by
  rintro ⟨a,b,c⟩ ⟨hx,ha⟩
  change a = 0 at ha
  subst a
  obtain ⟨y,hy,z,hz,eq⟩ := tail n (products (n+3)) (products (n+6))
    (by simpa only [Nat.cast_add,Nat.cast_ofNat] using onto (n+3))
    (by simpa only [Nat.cast_add,Nat.cast_ofNat] using onto (n+6))
    (by simpa only [Nat.cast_add,Nat.cast_ofNat] using products_mem (n+3))
    b c (small_linear_mem n hx) (small_quadratic_mem n hx)
  have hm : y ∈ fiberGroup.M ((n : ℤ)+3) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,Submodule.mem_toAddSubgroup] using
      products_mem (n+3) hy
  have hn : z ∈ fiberGroup.M ((n : ℤ)+3+3) := by
    rw [show (n : ℤ)+3+3 = (n : ℤ)+6 by omega]
    simpa only [Nat.cast_add,Nat.cast_ofNat,Submodule.mem_toAddSubgroup] using
      products_mem (n+6) hz
  refine ⟨_,(fiberGroup.M _).add_mem ((fiberGroup.M _).toAddSubgroup.zsmul_mem hm (-2 : ℤ))
    (fiberGroup.v_mem _ hn),?_⟩
  simpa only [Prod.smul_mk,smul_zero] using eq.symm

def twoCuts := AddSubgroup.closure {correctedWord [2],correctedWord [1,1]}
def sevenCuts := AddSubgroup.closure (correctedWord '' {l | l ∈ fiveLists})
def twentyCuts := AddSubgroup.closure (correctedWord '' {l | l ∈ [8] :: Eight.columns})

private theorem two_mem : twoCuts ≤ (fiberGroup.M 2).toAddSubgroup := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  rcases (show x = correctedWord [2] ∨ x = correctedWord [1,1] by simpa using hx) with rfl|rfl
  · exact two.1.1
  · exact two.2.1

private theorem seven_mem : sevenCuts ≤ (fiberGroup.M 5).toAddSubgroup := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨l,hl,rfl⟩
  exact (seven l hl).1

private theorem twenty_mem : twentyCuts ≤ (fiberGroup.M 8).toAddSubgroup := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨l,hl,rfl⟩
  have valid : ∀ m ∈ [8] :: Eight.columns, m.sum = 8 ∧ (∀ i ∈ m, 0 < i) := by decide
  obtain ⟨wt,pos⟩ := valid l hl
  have h := (correctedWord_spec l pos).1
  rw [wt] at h
  exact h

/-- 任意の三つの通常の類の 4 倍を、余次元 2 の補正群で具体的に表示する。 -/
theorem four_coordinates :
    ∀ a ∈ chow X 2, ∀ b ∈ chow X 5, ∀ c ∈ chow X 8,
      (4 : ℤ) • (a,b,c) ∈ fiberGroup.M 2 ∧
      ∃ x ∈ twoCuts, ∃ y ∈ sevenCuts, ∃ z ∈ twentyCuts, x.1 = a ∧
        (4 : ℤ) • (a,b,c) = (4 : ℤ) • x + v ((-2 : ℤ) • y + v z) := by
  intro a ha b hb c hc
  rw [← two_onto] at ha
  obtain ⟨x,hx,rfl⟩ := ha
  have hm : x ∈ fiberGroup.M 2 := two_mem hx
  obtain ⟨y,hy,z,hz,eq⟩ := tail 2 sevenCuts twentyCuts seven_onto Eight.twenty_onto seven_mem
    (b-x.2.1) (c-x.2.2) ((chow X 5).sub_mem hb (small_linear_mem 2 hm))
      ((chow X 8).sub_mem hc (small_quadratic_mem 2 hm))
  have h : (4 : ℤ) • (x.1,b,c) = (4 : ℤ) • x + v ((-2 : ℤ) • y + v z) := by
    rw [← eq]
    rcases x with ⟨a,b',c'⟩
    simp only [Prod.smul_mk,Prod.mk_add_mk,add_zero,Prod.mk.injEq,true_and]
    constructor <;> abel
  refine ⟨?_,x,hx,y,hy,z,hz,rfl,h⟩
  change (4 : ℤ) • (x.1,b,c) ∈ fiberGroup.M 2
  rw [h]
  exact (fiberGroup.M 2).add_mem ((fiberGroup.M 2).toAddSubgroup.zsmul_mem hm _) (fiberGroup.v_mem 2
    ((fiberGroup.M 5).add_mem ((fiberGroup.M 5).toAddSubgroup.zsmul_mem (seven_mem hy) _)
      (fiberGroup.v_mem 5 (twenty_mem hz))))

#check kernel_four
#check four_coordinates
#print axioms kernel_four
#print axioms four_coordinates
end H4.Stacks433.Two.Cuts
end
