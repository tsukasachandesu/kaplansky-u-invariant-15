import H4TwoTransfer
import H4TwoFive
import H4TwoFirstWord

/-! # 一般ファイバーの二つの持ち上げを共通模型で比較する -/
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

theorem read_two {m : GrNumbers.Tests} {read : Carrier Gr.fiber →+ Triple}
    (table : TableMod m read) : twoGroup m ≤ seedGroup.comap read := by
  rintro _ ⟨x,hx,y,hy,z,hz,rfl,he,ht⟩
  change read (GrNumbers.toFiber x,GrNumbers.toFiber y,GrNumbers.toFiber z) ∈ seedGroup
  rw [mem_seed_iff,table x hx y hy z hz,obstruction_degrees]
  have h : 8 ∣ 4 * (m.p11 x + sum5 (fun i => m.p5 i y)) := by omega
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h
  rw [Int.cast_mul,Int.cast_ofNat] at e
  exact Prod.ext rfl (Prod.ext e ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr ht))

/-- 先頭項を指定した持ち上げ。補正項の一致は共通模型に移した後だけでよい。 -/
def Matches (τ : Symmetric.F →+* ℂ) (q : CH Gr.fiber 8) (a : Carrier Gr.fiber) : Prop :=
  ∃ y ∈ fiberGroup.M 2, y.1 = q ∧
    restrictAll (fromGeneric τ 8) y = restrictAll (fromGeneric τ 8) a

private theorem Matches.read {q : CH Gr.fiber 8} {a : Carrier Gr.fiber}
    (h : Matches τ q a) {b : Direct.Tests (Target τ)} (e : EvenReads b)
    (ha : a ∈ twoGroup (readTests _ e)) :
    ∃ y ∈ fiberGroup.M 2, y.1 = q ∧ y ∈ seedGroup.comap (Direct.after b (fromGeneric τ 8)) := by
  obtain ⟨y,hy,eq,w⟩ := h
  refine ⟨y,hy,eq,?_⟩
  change Direct.probe b (restrictAll (fromGeneric τ 8) y) ∈ seedGroup
  rw [w]
  exact read_two (read_table b e) ha

theorem tests_of_matches {b : Direct.Tests (Target τ)} (e : EvenReads b)
    (r : Resolution π₀) (short : ShortTest fiberTerms r 2) (f : ModTwo fiberTerms r 5)
    (tail : ∀ x, Word Q 5 x → operation 5 r f (reduce 2 x) ∈ fiveImage (readTests _ e))
    {a c : Carrier Gr.fiber}
    (ha : Matches τ q2 a) (hc : Matches τ q11 c)
    (na : a ∈ twoGroup (readTests _ e)) (nc : c ∈ twoGroup (readTests _ e)) :
    TwoTests (readTests _ e) baseTerms ∧ FiveTest (readTests _ e) baseTerms := by
  have table := read_table b e
  have form : fiberGroup.Formula r 2 :=
    A6.of_degree r 2 ((degree_iff_short _ r 2).mpr short)
  have le := two_of_lifts form (seedGroup.comap (Direct.after b (fromGeneric τ 8)))
    ((v_of_words _ r f tail).trans (read_two table)) (ha.read e na) (hc.read e nc)
  exact ⟨two_of_fiber _ _ table le, five_of_fiber _ _ table le⟩

#print axioms read_two
#print axioms tests_of_matches

open H4.Work.T09.Direct

/-- 第 8 行に関する整数値の 4 倍性が、法 2 での目標部分群への所属を与える。 -/
theorem image_of_four (b : Direct.Tests (Target τ)) (e : EvenReads b)
    {x : G} (hx : x ∈ degree Gr.scheme 0 8)
    (h : 2 * (sample b 8 x : ZMod 8) = 0) :
    reduce 2 (Gr.restrictCH x) ∈ fiveImage (readTests b e) := by
  have h4 : 4 ∣ sample b 8 x := by
    have d : 8 ∣ (2 : ℤ) * sample b 8 x := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
      rw [Int.cast_mul,Int.cast_ofNat]
      exact h
    omega
  have hg : GrNumbers.toFiber x ∈ chow Gr.fiber 8 := by
    have hd : GrNumbers.toFiber x ∈ degree Gr.fiber 8 8 := by
      obtain ⟨z,hz,ez⟩ := restrict_degree hx
      exact ⟨z,hz,congrArg (reduce 8) ez⟩
    rw [← Low.chow_eq π₀ 8] at hd
    exact hd
  refine ⟨GrNumbers.toFiber x,⟨⟨x,hx,rfl,?_⟩,hg⟩,residue_reduce _ _ _⟩
  change 2 ∣ sample b 8 (projectCH grGrading 0 8 x) / 2 + 0 + 0 + 0 + 0
  rw [projectCH_fix _ hx]
  omega

/-- 添字は通常の Chern 次数。試験束の列番号へ移す時だけ 1 を引く。 -/
def indices (l : List ℕ) : List ℕ := l.map fun n => n-1

abbrev Safe (l : List ℕ) : Prop :=
  (indices l).sum + (indices l).length = 8 ∧
  ((∀ u ∈ indices l, u < 7) ∧ 4 ∣ scale (indices l) ∨
    ∃ j : Fin 20, j ≠ 8 ∧ indices l = factors j)

def topWord (U : ℕ → AddMonoid.End G) (l : List ℕ) : CH Gr.fiber 2 :=
  reduce 2 (Gr.restrictCH (listWord U (indices l)))

theorem topWord_mem (s : Sweeps.Step U S) (e : EvenReads S.moments.tests)
    (l : List ℕ) (hl : Safe l) :
    topWord U l ∈ fiveImage (readTests _ e) := by
  obtain ⟨wt,h⟩ := hl
  have hx := listWord_degree U (indices l)
  rw [wt] at hx
  apply image_of_four _ e hx
  rcases h with ⟨ok,d⟩ | ⟨j,hj,eq⟩
  · obtain ⟨a,ha⟩ := sample_list s (indices l) ok wt.le 8
    obtain ⟨k,hk⟩ := d
    rw [ha,zsmul_eq_mul,hk,Int.cast_mul,Int.cast_ofNat,← mul_assoc,← mul_assoc,
      show (2 : ZMod 8) * 4 = 0 by decide,zero_mul,zero_mul]
  · rw [eq]
    change 2 * (sample S.moments.tests 8 (grWord U j) : ZMod 8) = 0
    rw [← sample_cast,s.read_word,map_zsmul,read_col,if_neg (Ne.symm hj),smul_zero,mul_zero]

#print axioms topWord_mem
end H4.Stacks433.Two
end
