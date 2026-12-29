import H4TowerNineCompare
import H4TowerScalar

/-! # 第 8 行と五重交点の差を一つの整数次数として取り出す -/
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
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}


open H4.Work.T09.Direct Kaplansky TowerNine
variable (f)

/-- 分母を払った交点次数。使うのは余次元 8 に対する 5 項だけ。 -/
def num (i : Fin 20) (x : CH (model f) 0) : ℤ :=
  Direct.scale (dualFactors i) * Rational.measure f i x

def extra (x : CH (model f) 0) : ℤ :=
  num f 12 x + 5 * num f 17 x - 3 * num f 18 x - num f 10 x - num f 16 x

def adjusted (x : CH (model f) 0) : ℤ := Rational.slice f x + 2 * extra f x

/-- 表を使わず、同じ Q₈ に作用させる 5 語だけで補正できる。 -/
def poly (y : CH (model f) 0) : CH (model f) 0 :=
  applyList (Q f) [0,3,4,6] y + (5:ℤ) • applyList (Q f) [0,0,3,4,5] y -
    (3:ℤ) • applyList (Q f) [0,0,2,4,6] y - applyList (Q f) [1,3,4,5] y -
    applyList (Q f) [0,1,2,3,6] y

private theorem end_eight (l : List ℕ) (x : CH (model f) 0) :
    applyList (Q f) (l ++ [7]) x = Q f 8 (applyList (Q f) l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih (Q f (i+1) x)

theorem extra_degree (x : CH (model f) 0) :
    extra f x = PointCut.degreeOn f (Q f 8 (poly f (TopNumbers.select f 8 x))) := by
  let y := TopNumbers.select f 8 x
  have e (i : Fin 20) (l : List ℕ) (hi : (Direct.index i).1 = 8)
      (hl : dualFactors i = l ++ [7]) :
      num f i x = PointCut.degreeOn f (Q f 8 (applyList (Q f) l y)) := by
    rw [num,scaled_measure,hi,hl,numerator,end_eight]
  rw [extra,e 12 [0,3,4,6] rfl rfl,e 17 [0,0,3,4,5] rfl rfl,
    e 18 [0,0,2,4,6] rfl rfl,e 10 [1,3,4,5] rfl rfl,e 16 [0,1,2,3,6] rfl rfl]
  simp only [poly,map_add,map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id]
  rfl

theorem adjusted_mod (x : CH (model f) 0) :
    adjusted f x % 256 = (32 * (splitTests f).D 8 (restriction f 0 x)) % 256 := by
  let m := fun j => Rational.measure f j x
  rw [adjusted,extra,slice_measure,split_measure]
  change (32 * m 9 + 2 * (16 * m 12 + 5 * (16 * m 17) - 3 * (16 * m 18) -
    32 * m 10 - 32 * m 16)) % 256 =
    (32 * (-32*m 8 + (25*m 9 + (-722*m 10 + (1776*m 11 +
    (1769*m 12 + (-1944*m 13 + (-24*m 14 + (344*m 15 + (-258*m 16 +
    (21*m 17 + (-771*m 18 + (320*m 19 + 0))))))))))))) % 256
  omega

theorem reading_int (x : CH (model f) 0) :
    reading f 8 (reduce 8 x) = ↑((splitTests f).D 8 (restriction f 0 x)) := by
  rw [reading,AddMonoidHom.comp_apply,restriction8,mod8_reduce,Direct.read,splitTests,
    extract_dual,modEight_reduce]
  rfl

theorem reading_iff (x : CH (model f) 0) :
    reading f 8 (reduce 8 x) = 0 ↔ (256:ℤ) ∣ adjusted f x := by
  rw [reading_int,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e := adjusted_mod f x
  norm_num only [Nat.cast_ofNat]
  omega

theorem reading_four (x : CH (model f) 0) :
    reading f 8 (reduce 8 x) = 4 ↔ adjusted f x % 256 = 128 := by
  rw [reading_int]
  change _ = ((4:ℤ) : ZMod 8) ↔ _
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,adjusted_mod]
  norm_num only [Nat.cast_ofNat]
  omega

#check extra_degree
#check reading_iff
#print axioms extra_degree
#print axioms adjusted_mod
#print axioms reading_int
#print axioms reading_iff
#print axioms reading_four
end H4.Stacks433.TowerDelta
end
