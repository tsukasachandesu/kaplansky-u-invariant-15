import H4TowerDeltaFour
import H4TowerDeltaNumbers
import H4BShort
import H4BGap

/-!
# 式 (8)　通常成分を降ろした後の補正差を vγ と書く

`split_over` と `split_four` が与える差 z（第一成分が零）を、
同じ拡大体の実際の補正群の元 γ ∈ M⁵ で z = vγ と書く。
核の等式 M² ∩ ker red = vM⁵ は余次元 2 の `B.ShortTest` と同値である
（`kernel_iff_test`、`test_of_kernel`）。ここでは ShortTest を仮定として残す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2 Kaplansky
open H4.Generic.Cycles.Low
open Kap15.LowFlag

section kernel
variable (f : K₀ →+* F)

local notation "TT" => D5.terms @D5.allModels f
local notation "CC" => corrected (D5.terms @D5.allModels f)
local notation "RR" => resolve f

/-- 核の等式と余次元 2 の ShortTest。`D5.allModels` は実際の余接層の模型。 -/
theorem kernel_iff_test :
    ((CC).M 2).toAddSubgroup ⊓ (reduction TT).red.ker = (CC).multiples 2 ↔
      B.ShortTest TT RR 2 := by
  have := charZero_stage f
  exact B.kernel_iff_short (p := proj f) RR 2

/-- 共通の核の命題。第一成分が零の元は実際の γ ∈ M⁵ により vγ と書ける。 -/
theorem eq8_kernel (test : B.ShortTest TT RR 2) :
    let C := CC
    ∀ z : Family.M₂ (@D5.terms @D5.allModels) f,
      z.val.1 = 0 → ∃ γ : C.M 5, z.val = C.v γ.val := by
  intro C z hz
  have mem : z.val ∈ ((CC).M 2).toAddSubgroup ⊓ (reduction TT).red.ker :=
    ⟨(identify TT z).property, hz⟩
  have mult : z.val ∈ (CC).multiples 2 := ((kernel_iff_test f).mpr test).le mem
  obtain ⟨γ,hγ,e⟩ := mult
  exact ⟨⟨γ,hγ⟩,e.symm⟩

/-- 逆向き。核の命題から ShortTest が従うので、仮定は弱められない。 -/
theorem test_of_kernel
    (h : ∀ z : Family.M₂ (@D5.terms @D5.allModels) f,
      z.val.1 = 0 → ∃ γ : (CC).M 5, z.val = (CC).v γ.val) :
    B.ShortTest TT RR 2 := by
  have := charZero_stage f
  refine (kernel_iff_test f).mp (le_antisymm ?_ ?_)
  · rintro x ⟨hx,hr⟩
    obtain ⟨γ,e⟩ := h ((identify TT).symm ⟨x,hx⟩) hr
    exact ⟨γ.val,γ.property,e.symm⟩
  · have gen := canonical_kernel (p := proj f) RR 2
    exact le_sup_left.trans gen.ge

#check @eq8_kernel
#print axioms kernel_iff_test
#print axioms eq8_kernel
#print axioms test_of_kernel
end kernel

section extension
variable {f : K₀ →+* F}

/-- 通常 CH² の全射性（係数 8）と拡大先の ShortTest から式 (8) の三成分の等式。 -/
theorem eq8_of_onto {g : F →+* E} (onto : H4.Tower.Onto f g 8)
    (test : B.ShortTest (D5.terms @D5.allModels (g.comp f)) (resolve (g.comp f)) 2) :
    let C := corrected (D5.terms @D5.allModels (g.comp f))
    ∀ y : Family.M₂ (@D5.terms @D5.allModels) (g.comp f),
      ∃ (x : Family.M₂ (@D5.terms @D5.allModels) f) (γ : C.M 5),
        y.val = restrictAll (baseRes f g 8) x.val + C.v γ.val := by
  intro C y
  obtain ⟨x,z,hz,e⟩ := split_over onto y
  obtain ⟨γ,hγ⟩ := eq8_kernel (g.comp f) test z hz
  exact ⟨x,γ,by rw [e,hγ]⟩

/-- 一般ファイバー L = F(Q(s))。 -/
theorem eq8_sixteen (q : Fin 16 → F) (hq : Aniso q)
    [Fact (∀ t : Rat14 F, t ^ 2 ≠ rad q + 0*t)]
    (test : B.ShortTest (D5.terms @D5.allModels ((algebraMap F (Quad q)).comp f))
      (resolve ((algebraMap F (Quad q)).comp f)) 2) :
    let C := corrected (D5.terms @D5.allModels ((algebraMap F (Quad q)).comp f))
    ∀ y : Family.M₂ (@D5.terms @D5.allModels) ((algebraMap F (Quad q)).comp f),
      ∃ (x : Family.M₂ (@D5.terms @D5.allModels) f) (γ : C.M 5),
        y.val = restrictAll (baseRes f (algebraMap F (Quad q)) 8) x.val + C.v γ.val :=
  eq8_of_onto (H4.Tower.onto_sixteen f q hq 8) test

variable {b : Fin 16 → F} [Fact (∀ t : Rat14 F, t ^ 2 ≠ rad b + 0*t)]
  {g : Quad b →+* E}
local notation "flagMap" => (g.comp (algebraMap F (Quad b)))
local notation "flagBase" => (RingHom.comp flagMap f)

omit [Fact (∀ t : Rat14 F, t ^ 2 ≠ rad b + 0*t)] in
/-- 旗体 K = F(Fl(1,2,3,4;s))。16・14・12・10 変数の四段を一度に扱う。 -/
theorem eq8_four (path : ChartPath F E flagMap [16,14,12,10])
    (test : B.ShortTest (D5.terms @D5.allModels flagBase) (resolve flagBase) 2) :
    let C := corrected (D5.terms @D5.allModels flagBase)
    ∀ y : Family.M₂ (@D5.terms @D5.allModels) flagBase,
      ∃ (x : Family.M₂ (@D5.terms @D5.allModels) f) (γ : C.M 5),
        y.val = restrictAll (baseRes f flagMap 8) x.val + C.v γ.val :=
  eq8_of_onto (H4.Tower.onto_ten_path path (by intro i hi; simp at hi; omega) 8) test

#check @eq8_sixteen
#check @eq8_four
#print axioms eq8_of_onto
#print axioms eq8_sixteen
#print axioms eq8_four
end extension

end H4.Stacks433.TowerDelta
end
