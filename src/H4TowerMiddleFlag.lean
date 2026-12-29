import H4TowerMiddleMeets
import H4TowerEightNineFlag

/-! # 式 (9) の中間項 m₅ + m₇ の偶性

指数下界 8 だけで m₅ と m₇ を消す。四段の旗上の第 2 行には m₂ だけが残る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.Two.Ground.TopNumbers
open H4.Work.T09 H4.Work.T09.Direct H4.FlagTests
namespace H4.Stacks433.EightNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

open H4.Work.T17 H4.Generic.Cycles.Low H4.LM.BaseChange H4.Tower.Cayley
namespace Middle
open H4.Stacks433.EulerGeometry
variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}} {r : ℕ}

local infixr:80 " ≫ₐ₅ " => CategoryStruct.comp

theorem eight (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f)))
    (p : Pairs (Kap15.coeff f) 6 4) (i : ℕ) (hi : i = 3 ∨ i = 4) (x : CH (model f) 0) :
    (8:ℤ) ∣ degreeOn f (Two.Ground.U f i x) := by
  have := charZero_stage f
  by_contra bad
  let b := algebraMap F (FieldOf F 15)
  let k := b.comp f
  let r := 6-i
  obtain ⟨W,hw,fail⟩ := bad_plane f b i hi x bad
  obtain ⟨v,li,iso⟩ := axes_of_pairs f p (r:=r) (by unfold r;omega)
  have := source_noetherian _ W
  let P := total k W r
  let w := P.f ≫ₐ₅ modelMap f b rfl
  let π := projection k W r
  let s := std (axis W.qp r)
  let a := functional v π s (Kap15.coeff f)
  have reg : ∀ l, (line W.qp r).IsSection (a l) :=
    functional_regular v π s (std_regular (axis W.qp r))
  obtain ⟨y,_,hy,off⟩ := fail a reg
  have sq : IsPullback (toRays k W r) (rays k W r).f Two.Ground.space.f
      (w ≫ₐ₅ Family.forget f) := by
    unfold w
    rw [Category.assoc,Family.map_forget]
    exact (across_square (bundle k) P).paste_horiz (Two.Ground.square k)
  have hπ : (w ≫ₐ₅ Family.proj f) = π ≫ₐ₅ Gr.Curve.arrow b := by
    unfold w π projection
    rw [Category.assoc,(model_square f b rfl).w,Category.assoc]
  have le : w y ≤ modelMap f b rfl W.image :=
    ((genericPoint_specializes ((space W.qp r).f y)).map W.f.continuous).map
      (modelMap f b rfl).continuous
  have small : Order.height (w y) + r ≤ 6 := by
    have h := Order.height_mono le
    rw [hw] at h
    calc
      _ ≤ (i : ℕ∞) + r := add_le_add h le_rfl
      _ = 6 := by rw [← Nat.cast_add,show i + r = 6 by unfold r;omega];norm_num
  apply hy
  exact meets_fifteen (coeff_ne f) idx (meets f π w hπ sq v li iso s
    (std_regular (axis W.qp r)) (std_spans _) y small off)

#print axioms eight
end Middle

theorem middle_index (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f))) (x : CH (model f) 0) :
    (2:ℤ) ∣ Rational.measure f 5 x + Rational.measure f 7 x := by
  obtain ⟨K,_,b,hb,⟨p⟩,all⟩ := middle_over f idx
  obtain ⟨z,hz⟩ := all x
  dsimp only at hz
  have h₄ := Middle.eight (b.comp f) hb p 4 (Or.inr rfl) (Q (b.comp f) 1 (Q (b.comp f) 3 z))
  have h₃ := Middle.eight (b.comp f) hb p 3 (Or.inl rfl)
    (Two.Ground.U (b.comp f) 2 (Q (b.comp f) 3 z))
  omega

theorem five_index (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f))) (x : CH (model f) 0) :
    (2:ℤ) ∣ Rational.measure f 5 x := by
  have := middle_index f idx x
  have := seven f idx x
  omega

theorem middle_flag {g : F →+* E} (hist : Reached F f)
    (path : ChartPath F E g [16,14,12,10]) (x : CH (model (g.comp f)) 0) :
    (2:ℤ) ∣ Rational.measure (g.comp f) 5 x + Rational.measure (g.comp f) 7 x :=
  middle_index (g.comp f) (flag_bound_of_reached hist path) x

theorem flag_row_two {g : F →+* E} (hist : Reached F f)
    (path : ChartPath F E g [16,14,12,10]) (x : CH (model (g.comp f)) 0) :
    (2:ℤ) ∣ (splitTests (g.comp f)).D 2 (restriction (g.comp f) 0 x) ↔
      (2:ℤ) ∣ Rational.measure (g.comp f) 2 x := by
  rw [flag_two f hist path]
  exact dvd_add_left (middle_flag f hist path x)

theorem row_two_high (idx : IndexBound F 4 (EvenAlg (Kap15.coeff f))) (x : CH (model f) 0) :
    (2:ℤ) ∣ (splitTests f).D 2 (restriction f 0 x) := by
  have a := row_two f x
  have b := two_high f idx x
  have c := five_index f (idx.weaken (by decide)) x
  omega


theorem flag_row_number {g : F →+* E} (hist : Reached F f)
    (path : ChartPath F E g [16,14,12,10]) (x : CH (model (g.comp f)) 0) :
    (2:ℤ) ∣ (splitTests (g.comp f)).D 2 (restriction (g.comp f) 0 x) ↔
      (64:ℤ) ∣ Rational.numerator (g.comp f) [2,3,5,6,7]
        (TopNumbers.select (g.comp f) 5 x) :=
  (flag_row_two f hist path x).trans (two_number (f:=g.comp f) x)

section
open H4Index
variable {f : K₀ →+* F} {t : Fin 16 → F}
  [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] (d : Indices f t)

theorem row_two_at_four (hist : Reached F f) (he : d.s 4 = 4) (x : CH (model (onFlag d)) 0) :
    (2:ℤ) ∣ (splitTests (onFlag d)).D 2 (restriction (onFlag d) 0 x) :=
  (flag_row_two f hist d.kRun.path x).mpr (two_at_four d he x)

/-- 非偶性なら最後の指数低下が実際に起こり、同じ入力で整数試験にも失敗する。 -/
theorem last_obstruction (hist : Reached F f) (x : CH (model (onFlag d)) 0)
    (bad : ¬ (2:ℤ) ∣ (splitTests (onFlag d)).D 2 (restriction (onFlag d) 0 x)) :
    d.s 4 = 3 ∧ ¬ (64:ℤ) ∣ Rational.numerator (onFlag d) [2,3,5,6,7]
      (TopNumbers.select (onFlag d) 5 x) := by
  refine ⟨?_,fun h => bad ((flag_row_number f hist d.kRun.path x).mpr h)⟩
  rcases d.sLast with h|⟨h,_⟩
  · exact False.elim (bad (row_two_at_four d hist h x))
  · exact h
end

#check flag_row_number
#check row_two_at_four
#check last_obstruction
#print axioms flag_row_number
#print axioms row_two_at_four
#print axioms last_obstruction

#check middle_index
#check middle_flag
#check flag_row_two
#print axioms middle_index
#print axioms five_index
#print axioms middle_flag
#print axioms flag_row_two
#print axioms row_two_high
end H4.Stacks433.EightNine
end
