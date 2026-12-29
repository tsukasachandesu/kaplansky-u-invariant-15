import H4EulerIndexEighth
import H4EulerTopLoss

/-! # 一つの整数交点次数による H4 の判定
分裂体の双対行列も、複素数体への埋め込みも、帰納変数には含めない。
全ての体で分裂後の第 9 測定値が元の体での五重交点次数の 1/32 になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}

variable (f)

/-- 整数で 32 を除いてから法 8 に落とす。 -/
def ninth : CH (model f) 8 →+ ZMod 8 :=
  (H4.FlagTests.modEight (rawTest _ (split_even f) 9)).comp (restriction f 8)

theorem ninth_reduce (x : CH (model f) 0) :
    ninth f (reduce 8 x) = ↑(measure f 9 x) := by
  rw [ninth,AddMonoidHom.comp_apply,restriction8,mod8_reduce,modEight_reduce]
  rfl

theorem ninth_base (g : F →+* E) (x : CH (model f) 8) :
    ninth (g.comp f) (baseRes f g 8 x) = ninth f x := by
  obtain ⟨z,rfl⟩ := reduce_surjective 8 x
  rw [baseRes8,mod8_reduce,ninth_reduce,ninth_reduce,measure_map]

theorem ninth_closed [IsAlgClosed E] (g : F →+* E) (x : CH (model f) 8) :
    H4.FlagTests.modEight (rawTest _ (closed_even (g.comp f)) 9) (baseRes f g 8 x) = ninth f x := by
  obtain ⟨z,rfl⟩ := reduce_surjective 8 x
  rw [baseRes8,mod8_reduce,modEight_reduce,ninth_reduce,← measure_map f g]
  congr 1
  rw [Rational.measure,rawTest,rawTest,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    restriction_base,← select_base (g.comp f) (Family.inclusion (g.comp f)),
    test_base (g.comp f) (Family.inclusion (g.comp f)) (closed_even _) (split_even _)]

/-- 測るのは Q₃ Q₄ Q₅ Q₆ Q₇ の次数だけでよい。 -/
theorem ninth_zero (x : CH (model f) 0) :
    ninth f (reduce 8 x) = 0 ↔ (256:ℤ) ∣ Rational.slice f x := by
  rw [ninth_reduce,ZMod.intCast_zmod_eq_zero_iff_dvd,slice_measure]
  norm_num only [Nat.cast_ofNat]
  omega

theorem twice_ninth (x : CH (model f) 0) :
    2 * ninth f (reduce 8 x) = 0 ↔ (128:ℤ) ∣ Rational.slice f x := by
  rw [two_mul, ← map_add, ← map_add, ninth_zero,map_add]
  omega

theorem four_ninth (x : CH (model f) 0) :
    4 * ninth f (reduce 8 x) = 0 ↔ (64:ℤ) ∣ Rational.slice f x := by
  have e : (4:ZMod 8) = 2 * 2 := by decide
  rw [e,mul_assoc,two_mul (ninth f (reduce 8 x)),← map_add,← map_add,twice_ninth,map_add]
  omega

theorem ninth_four_value (x : CH (model f) 0) :
    ninth f (reduce 8 x) = 4 ↔ Rational.slice f x % 256 = 128 := by
  rw [ninth_reduce,slice_measure]
  change (↑(measure f 9 x) : ZMod 8) = ((4 : ℤ) : ZMod 8) ↔ _
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num only [Nat.cast_ofNat]
  omega

/-- 終端の入射類の値は常に 1。 -/
theorem ninth_incidence (v : V → F) (hv : v ≠ 0) (iso : Diag (Kap15.coeff f) v = 0) :
    ninth f (reduce 8 (incidence f v)) = 1 := by
  have e := (slice_measure f (incidence f v)).symm.trans (slice_incidence f v hv iso)
  rw [ninth_reduce,show measure f 9 (incidence f v) = 1 by omega,Int.cast_one]

def Good (f : K₀ →+* F) : Prop :=
  ∀ x : Family.M₂ (@D5.terms @D5.allModels) f, ninth f x.val.2.2 = 0

theorem four_of_good (good : Good f) (x : CH (model f) 0) :
    (64:ℤ) ∣ Rational.slice f x := by
  let t := D5.terms @D5.allModels f
  let C := corrected t
  let a := TopNumbers.select f 8 x
  have ha : a ∈ degree (model f) 0 8 := projectCH_mem _ _ _ _
  have hm : reduce 8 a ∈ Corrected.chow (model f) 8 := by
    apply (Low.chow_eq (proj f) 8).ge
    obtain ⟨z,hz,h⟩ := ha
    exact ⟨z,hz,by rw [← h]; rfl⟩
  obtain ⟨u,hu⟩ := (reduction t).surjective (resolve f) 8 ⟨_,hm⟩
  change u.val.1 = reduce 8 a at hu
  have e := good ((identify t).symm ⟨C.v (C.v u.val),C.v_mem 2 (C.v_mem 5 u.property)⟩)
  change ninth f (timesV _ (timesV _ u.val)).2.2 = 0 at e
  rw [Truncated.square] at e
  change ninth f ((4:ℤ) • u.val.1) = 0 at e
  rw [hu,map_zsmul,zsmul_eq_mul,Int.cast_ofNat,four_ninth,slice_fix f ha] at e
  exact e

theorem aniso (good : Good f) : Aniso (Kap15.coeff f) := by
  intro v hv
  by_contra ne
  have iso : Diag (Kap15.coeff f) v = 0 := by
    simpa only [Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul,_root_.sq] using hv
  have h := four_of_good f good (incidence f v)
  rw [slice_incidence f v ne iso] at h
  omega

#check four_of_good
#check aniso
#print axioms ninth_base
#print axioms ninth_closed
#print axioms ninth_zero
#print axioms twice_ninth
#print axioms four_ninth
#print axioms ninth_four_value
#print axioms ninth_incidence
#print axioms four_of_good
#print axioms aniso
end H4.Stacks433.TowerNine
end
