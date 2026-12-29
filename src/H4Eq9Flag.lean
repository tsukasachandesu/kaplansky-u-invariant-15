import H4Eq9Three
import H4Eq8Both
import H4TowerPlaneFive
import H4TowerNewtonSource
import H4TowerDeltaPath

/-! # 式 (9)　旗体の補正の消滅

担当：Claude（`H4Eq9Split.md`）。監査書 §6。

模型項の偶性（監査書 §4、pi の `Eq9.model_even`）を引数に取る形でまず閉じる。
この引数は `H4Eq9Main` で外す。 -/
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
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option relaxedAutoImplicit false
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]

open Kaplansky
open H4.Generic.Cycles.Low
open H4.Work.T09.Direct TowerNine PointCut H4.Stacks433.EulerGeometry
open H4.Stacks433.EightNine H4.Stacks433.Plane H4.Tower.Newton
attribute [local instance] IndexDegree.model_proper

/-- 模型項の偶性。監査書 §4 の結論の型。 -/
def ModelEven : Prop :=
  ∀ (K : Type) [Field K] (g : K₀ →+* K) (x : CH (model g) 0),
    (2 : ℤ) ∣ degreeOn g (modelTerm g x)

section Flag
variable {f : K₀ →+* F} {t : Fin 16 → F}
  [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] {d : H4Index.Indices f t}

/-- 余次元 5 の全ての源で第一補正の整数は 64 で割れる。 -/
theorem flag_five (hm : ModelEven) (l : d.LastChart) (hist : Reached F f)
    (W : Source (proj (onFlag d))) (hw : Corrected.codim W = 5) :
    (64 : ℤ) ∣ sourceFirst (onFlag d) W := by
  refine (combined_iff l hist W hw).mpr ?_
  obtain ⟨K, _, j, _, u, v, h, _, e⟩ := combined_step (onFlag d) W hw
  have := charZero_stage (j.comp (onFlag d))
  have even : (2 : ℤ) ∣ degreeOn (j.comp (onFlag d)) v :=
    realized_even (j.comp (onFlag d)) h
      (fun V hd => H4.Stacks433.Eq9Three.three_even (j.comp (onFlag d)) V hd)
      (hm K (j.comp (onFlag d)) u)
  rw [e]
  obtain ⟨z, hz⟩ := even
  exact ⟨z, by rw [hz]; ring⟩

/-- 監査書 §6 の前半。核の全ての元の第一補正は 4 倍で消える。`previous` は使わない。 -/
theorem flag_tail (hm : ModelEven) (l : d.LastChart) (hist : Reached F f) :
    ∀ γ ∈ (corrected (D5.terms @D5.allModels (onFlag d))).M 5,
      4 * reading (onFlag d) 8 γ.2.1 = 0 := by
  let L := onFlag d
  let C := corrected (D5.terms @D5.allModels L)
  let a : CH (model L) 8 →+ ZMod 8 :=
    AddMonoidHom.mk' (fun z => 4 * reading L 8 z) (by intros; rw [map_add, mul_add])
  let b : Carrier (model L) →+ ZMod 8 :=
    a.comp ((AddMonoidHom.fst _ (CH (model L) 8)).comp (AddMonoidHom.snd (CH (model L) 8) _))
  suffices incl : (C.M 5).toAddSubgroup ≤ b.ker from fun γ h => incl h
  refine C.M_le 5 _ (fun W hw => ?_) ?_
  · change 4 * reading L 8 ((D5.terms @D5.allModels L) W).1 = 0
    have five := flag_five hm l hist W hw
    rw [first_source L W hw] at five
    rw [← (corrections L W).1, reading_int]
    have mod := adjusted_mod L
      (properPush W.f (Work.T03.descend _ W) 0 (firstClass L W))
    have even : (2 : ℤ) ∣ (splitTests L).D 8 (restriction L 0
        (properPush W.f (Work.T03.descend _ W) 0 (firstClass L W))) := by omega
    obtain ⟨n, hn⟩ := even
    rw [hn, Int.cast_mul]
    exact (by decide : ∀ r : ZMod 8, 4 * (((2 : ℤ) : ZMod 8) * r) = 0) _
  · rintro _ ⟨y, _, rfl⟩
    change 4 * reading L 8 ((-2 : ℤ) • y.1) = 0
    rw [map_zsmul, zsmul_eq_mul]
    exact (by decide : ∀ r : ZMod 8, 4 * (((-2 : ℤ) : ZMod 8) * r) = 0) _

/-- 旗体の補正差は 2 倍で消える。`hm` は監査書 §4 の結論。 -/
theorem eq9_flag_of_model (hm : ModelEven) (l : d.LastChart) (hist : Reached F f)
    (previous : ∀ y : Family.M₂ (@D5.terms @D5.allModels) f,
      reading f 8 y.val.2.2 + 4 * reading f 1 y.val.1 = 0) :
    ∀ w : Family.M₂ (@D5.terms @D5.allModels) (onFlag d),
      2 * reading (onFlag d) 8 w.val.2.2 = 0 := by
  have path := d.kRun.path
  refine (flag_from_previous path previous).mpr ((kernel_checks (onFlag d) 2).mp ?_)
  intro y hy
  obtain ⟨γ, e⟩ := eq8_kernel_closed (onFlag d) y hy
  have row : y.val.2.2 = (-2 : ℤ) • γ.val.2.1 := by
    rw [e]
    rfl
  rw [row, map_zsmul, zsmul_eq_mul]
  exact (by decide : ∀ r : ZMod 8, 4 * r = 0 → ((2 : ℤ) : ZMod 8) * (((-2 : ℤ) : ZMod 8) * r) = 0)
    _ (flag_tail hm l hist γ.val γ.property)

end Flag

#print axioms flag_five
#print axioms flag_tail
#print axioms eq9_flag_of_model
end H4.Stacks433.TowerDelta
end
