import H4TowerNine

/-! # 到達体の第 8 行と一つの交点次数は法 4 で一致する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}

open H4.Work.T09.Direct Kaplansky

theorem four_difference (hist : Reached F f) (x : CH (model f) 0) :
    (4:ℤ) ∣ (splitTests f).D 8 (restriction f 0 x) - Rational.measure f 9 x := by
  have := charZero_stage f
  have hd := fun j => index_measure f ((index_tower hist).bound (coeff_ne f)) le_rfl j x
  let m := fun j => Rational.measure f j x
  have h10 : (64:ℤ) ∣ 32*m 10 := hd 10
  have h12 : (64:ℤ) ∣ 16*m 12 := hd 12
  have h16 : (64:ℤ) ∣ 32*m 16 := hd 16
  have h17 : (64:ℤ) ∣ 16*m 17 := hd 17
  have h18 : (64:ℤ) ∣ 16*m 18 := hd 18
  rw [split_measure]
  change (4:ℤ) ∣ (-32*m 8 + (25*m 9 + (-722*m 10 + (1776*m 11 +
    (1769*m 12 + (-1944*m 13 + (-24*m 14 + (344*m 15 + (-258*m 16 +
    (21*m 17 + (-771*m 18 + (320*m 19 + 0)))))))))))) - m 9
  omega

/-- 到達体での任意の法 8 の Chow 類に成立する。 -/
theorem twice_reading (hist : Reached F f) (x : CH (model f) 8) :
    2 * reading f 8 x = 2 * ninth f x := by
  obtain ⟨z,rfl⟩ := reduce_surjective 8 x
  rw [ninth_reduce,reading,AddMonoidHom.comp_apply,restriction8,mod8_reduce,
    Direct.read,splitTests,extract_dual,modEight_reduce]
  change 2 * (↑((splitTests f).D 8 (restriction f 0 z)) : ZMod 8) = _
  rw [← sub_eq_zero,← mul_sub,← Int.cast_sub,← Int.cast_ofNat (R:=ZMod 8) (n:=2),
    ← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := four_difference hist z
  norm_num only [Nat.cast_ofNat]
  omega

theorem twice_test {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ}
    (hist : Reached F f) (h : σ.comp f = H4.CommonField.root τ) (x : CH (model f) 8) :
    2 * Direct.read (topTests τ) 8 (toTarget h 8 x) = 2 * ninth f x := by
  rw [← twice_reading hist]
  suffices e : ∀ {a : K₀ →+* ℂ} (e : σ.comp f = a),
      Direct.read (closedTests a) 8 (toTarget e 8 x) = reading f 8 x by rw [topTests,e h]
  rintro a rfl
  exact read_closed f σ 8 x

theorem twice_criterion (hist : Reached F f) (x : CH (model f) 0) :
    2 * reading f 8 (reduce 8 x) = 0 ↔ (128:ℤ) ∣ Rational.slice f x := by
  rw [twice_reading hist,twice_ninth]

#check twice_test
#print axioms four_difference
#print axioms twice_reading
#print axioms twice_test
#print axioms twice_criterion
end H4.Stacks433.TowerNine
end
