import H4TowerDeltaFlag

/-! # 二重平面の比較から Q₈ の補正を消す
旗の法 4 の差が点の体から来る二倍なら、追加次数の寄与は零になる。
点の計算に使う類と、法 4 の持ち上げを一致させる必要はない。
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
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}


open H4.Generic.Cycles.Low Kaplansky
variable (f)

theorem extra_base (g : F →+* E) (x : CH (model f) 0) :
    extra (g.comp f) (baseRes f g 0 x) = extra f x := by
  simp only [extra,num,measure_map]

theorem extra_sub (x y : CH (model f) 0) :
    extra f (x-y) = extra f x - extra f y := by
  simp only [extra,num,Rational.measure,map_sub]
  ring

theorem extra_smul (n : ℤ) (x : CH (model f) 0) :
    extra f (n • x) = n * extra f x := by
  simp only [extra,num,Rational.measure,map_zsmul,zsmul_eq_mul,Int.cast_id]
  ring

theorem extra_mod_four (hi : IndexBound F 3 (EvenAlg (Kap15.coeff f)))
    (x y : CH (model f) 0) (eq : reduce 4 x = reduce 4 y) :
    extra f x % 128 = extra f y % 128 := by
  have h : reduce 4 (x - y) = 0 := by rw [map_sub,eq,sub_self]
  obtain ⟨z,hz⟩ := (reduce_exact 4 _).mp h
  have e := congrArg (extra f) hz
  rw [extra_sub,extra_smul] at e
  have t := extra_flag f hi z
  omega

variable {K : Type} [Field K] (g : F →+* E) (b : E →+* K)
local notation "ptF" => g.comp f
local notation "flF" => b.comp (g.comp f)

/-- 旧総和の比較に必要な補正の相殺。法 4 での持ち上げには
    点側の特定の第一補正を指定しない。 -/
theorem cancel (hist : Reached E ptF) (hi : IndexBound K 3 (EvenAlg (Kap15.coeff flF)))
    (Z : CH (model f) 0) (U : CH (model flF) 0)
    (lift : ∃ T : CH (model ptF) 0,
      reduce 4 (baseRes ptF b 0 (baseRes f g 0 Z) - (2:ℤ) • U) =
      reduce 4 ((2:ℤ) • baseRes ptF b 0 T)) :
    (128:ℤ) ∣ extra f Z - 2 * extra flF U := by
  obtain ⟨T,hT⟩ := lift
  have e := extra_mod_four flF hi _ _ hT
  rw [extra_sub,extra_smul,extra_smul,extra_base,extra_base,extra_base] at e
  have h := extra_reached ptF hist T
  omega

theorem compare (hist : Reached E ptF) (hi : IndexBound K 3 (EvenAlg (Kap15.coeff flF)))
    (Z : CH (model f) 0) (U : CH (model flF) 0) (G : CH (model ptF) 0)
    (lift : ∃ T : CH (model ptF) 0,
      reduce 4 (baseRes ptF b 0 (baseRes f g 0 Z) - (2:ℤ) • U) =
      reduce 4 ((2:ℤ) • baseRes ptF b 0 T)) :
    (adjusted f Z - 2 * adjusted flF U + 2 * adjusted ptF G) % 256 =
    (Rational.slice f Z - 2 * Rational.slice flF U + 2 * Rational.slice ptF G) % 256 := by
  have e := cancel f g b hist hi Z U lift
  have a := extra_reached ptF hist G
  unfold adjusted
  omega

/-- 点の消滅を補正前の五重交点の合同式だけで判定する。 -/
theorem point_iff (hist : Reached E ptF) (hi : IndexBound K 3 (EvenAlg (Kap15.coeff flF)))
    (Z : CH (model f) 0) (U : CH (model flF) 0) (G : CH (model ptF) 0)
    (lift : ∃ T : CH (model ptF) 0,
      reduce 4 (baseRes ptF b 0 (baseRes f g 0 Z) - (2:ℤ) • U) =
      reduce 4 ((2:ℤ) • baseRes ptF b 0 T))
    (base : reading f 8 (reduce 8 Z) = 0)
    (flag : 2 * reading flF 8 (reduce 8 U) = 0) :
    2 * reading ptF 8 (reduce 8 G) = 0 ↔
      (256:ℤ) ∣ Rational.slice f Z - 2 * Rational.slice flF U + 2 * Rational.slice ptF G := by
  have e := compare f g b hist hi Z U G lift
  rw [reading_iff] at base
  rw [twice_row] at flag ⊢
  omega

#check compare
#check point_iff
#print axioms extra_base
#print axioms extra_sub
#print axioms extra_smul
#print axioms extra_mod_four
#print axioms cancel
#print axioms compare
#print axioms point_iff
end H4.Stacks433.TowerDelta
end
