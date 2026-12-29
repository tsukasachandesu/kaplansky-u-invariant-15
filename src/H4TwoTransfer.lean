import H4BInitialSpan
import H4EighthModels

/-! # 一般ファイバーの補正群から初期の三つの合同式を回収する -/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Work.T10 H4.Work.T10.Family
open H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Stacks433.A3 H4.Stacks433.B
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

local notation "ι₀" => RingHom.id K₀
local notation "p₀" => proj ι₀
attribute [local instance] H4.Work.T10.Family.noethStage H4.Work.T10.Family.stageIntegral
local instance : Smooth p₀ :=
  inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.fst (toBase ι₀) Gr.groundMap))
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber :=
  H4.Generic.Cycles.Diagonal.noeth (IAS.genericMap Gr.π)


abbrev baseTerms := D5.terms @D5.allModels ι₀
abbrev fiberTerms := (chernData D5.genericModels).terms
abbrev fiberGroup := corrected fiberTerms

/-- 補正項の次数から、余次元 2 の源の三成分を通常の Gr に同時に持ち上げる。 -/
theorem lift_two (W : Source p₀) (hw : codim W = 2) :
    ∃ x ∈ degree Gr.scheme 0 2, ∃ y ∈ degree Gr.scheme 0 5, ∃ z ∈ degree Gr.scheme 0 8,
      restrictAll (Initial.h 8) ((corrected baseTerms).gen W) =
        (toFiber x,toFiber y,toFiber z) := by
  obtain ⟨hy,hz⟩ := term_degrees (D5.allModels ι₀) W
  rw [hw] at hy hz
  obtain ⟨x,hx,ex⟩ := Gr.chow_onto 2 (h_chow 2 (leading_mem W hw))
  obtain ⟨y,hy,ey⟩ := Gr.chow_onto 5 (h_chow 5 hy)
  obtain ⟨z,hz,ez⟩ := Gr.chow_onto 8 (h_chow 8 hz)
  exact ⟨x,hx,y,hy,z,hz,Prod.ext ex.symm (Prod.ext ey.symm ez.symm)⟩

variable (m : Tests) (read : Carrier Gr.fiber →+ Triple) (table : TableMod m read)
include table

/-- 一般ファイバーでの読み取りが初期部分群に入れば、任意の同時持ち上げが二式を満たす。 -/
theorem congruences {x y z : G} (hx : x ∈ degree Gr.scheme 0 2)
    (hy : y ∈ degree Gr.scheme 0 5) (hz : z ∈ degree Gr.scheme 0 8)
    (h : read (toFiber x,toFiber y,toFiber z) ∈ seedGroup) :
    2 ∣ m.p11 x + sum5 (fun i => m.p5 i y) ∧
    8 ∣ H4.Work.T09.GrNumbers.Z (fun i => m.p8 i z) + 4*(m.p11 x - m.p2 x) := by
  rw [mem_seed_iff,table x hx y hy z hz,obstruction_degrees] at h
  obtain ⟨_,e⟩ := Prod.mk.inj h
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact ⟨H4.CommonField.Eighth.even_of_four _ a,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp b⟩

theorem two_of_fiber
    (h : (fiberGroup.M 2).toAddSubgroup ≤ seedGroup.comap read) :
    TwoTests m baseTerms := by
  intro W hw
  obtain ⟨x,hx,y,hy,z,hz,e⟩ := lift_two W hw
  refine ⟨x,hx,y,hy,z,hz,e,congruences m read table hx hy hz ?_⟩
  rw [← e]
  have H := D5.initial W (.inl hw)
  rw [hw] at H
  exact h H

omit table in
private theorem odd_of_dvd (a : Fin 14 → ℤ)
    (h : 8 ∣ (-2 : ℤ) * H4.Work.T09.GrNumbers.Z a) : 2 ∣ odd8 a := by
  unfold H4.Work.T09.GrNumbers.Z at h
  unfold odd8
  omega

/-- 同じ包含から余次元 5 の条件も得る。 -/
theorem five_of_fiber
    (h : (fiberGroup.M 2).toAddSubgroup ≤ seedGroup.comap read) :
    FiveTest m baseTerms := by
  intro W hw
  have hz := (term_degrees (D5.allModels ι₀) W).1
  rw [hw] at hz
  obtain ⟨y,hy,ey⟩ := Gr.chow_onto 5 (h_chow 5 (leading_mem W hw))
  obtain ⟨z,hz,ez⟩ := Gr.chow_onto 8 (h_chow 8 hz)
  refine ⟨z,hz,ez.symm,?_⟩
  let a := restrictAll (Initial.h 8) ((corrected baseTerms).gen W)
  have ha : a ∈ fiberGroup.M 5 := by
    have H := D5.initial W (.inr (.inl hw))
    rw [hw] at H
    exact H
  have H : read (timesV Gr.fiber a) ∈ seedGroup := h (fiberGroup.v_mem 2 ha)
  have e : timesV Gr.fiber a = (-2 : ℤ) • (toFiber 0,toFiber y,toFiber z) := by
    change (0,(-2 : ℤ) • Initial.h 8 (W.degree • prime 8 W.image),
      (-2 : ℤ) • Initial.h 8 (baseTerms W).1) = _
    change toFiber y = _ at ey
    change toFiber z = Initial.h 8 (baseTerms W).1 at ez
    rw [← ey,← ez]
    simp [toFiber]
  rw [mem_seed_iff,e,map_zsmul,map_zsmul,table 0 (AddSubgroup.zero_mem _) y hy z hz,
    obstruction_degrees] at H
  have tail := congrArg (fun a : Triple => a.2.2) H
  simp only [map_zero,sub_zero,mul_zero,add_zero,Prod.smul_mk,zsmul_eq_mul,
    Prod.snd_zero,← Int.cast_mul] at tail
  exact odd_of_dvd _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp tail)

#print axioms lift_two
#print axioms two_of_fiber
#print axioms five_of_fiber
end H4.Stacks433.Two
end
