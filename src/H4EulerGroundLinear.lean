import H4EulerGroundEven
import H4EulerGraded

/-!
# 分裂二次式の線形切断と補正係数

超平面の七乗を二等分した整数類を出発点とする。T の八乗を掛け、
さらに同じ超平面で切ると、三成分の直積で式 (5′) が成立する。
この計算では半分の類の補正部分群への所属は主張しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.LM.BaseChange
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground.Split
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000

attribute [local instance] noethStage stageIntegral rootsChar

section
variable {X : Scheme.{0}} (a : AddMonoid.End (CH X 8))

/-- T(h)^m。m 回の切断のうち、通常の h^m を除いた作用。 -/
def normal (m : ℕ) (x : Carrier X) : Carrier X :=
  (x.1,x.2.1 + m • (a^3) x.1,
    x.2.2 + m • (a^3) x.2.1 + (4*m+m.choose 2) • (a^6) x.1)

private theorem succ_power (m n : ℕ) (x : CH X 8) :
    (a^n) ((a^m) x) = (a^(m+n)) x := by
  rw [Nat.add_comm,pow_add]
  rfl

theorem corrected_power (m : ℕ) (x : Carrier X) :
    (H a ^ m) x = normal a m (Work.T06.lift (a^m) x) := by
  rw [Cuts.cut_power]
  simp only [normal,lift_apply]
  erw [succ_power a m 3 x.1,succ_power a m 3 x.2.1,succ_power a m 6 x.1]

theorem normal_commute (j m : ℕ) (x : Carrier X) :
    Work.T06.lift (a^j) (normal a m x) = normal a m (Work.T06.lift (a^j) x) := by
  simp only [normal,lift_apply,map_add,map_nsmul]
  erw [succ_power a j 3 x.1,succ_power a j 3 x.2.1,succ_power a j 6 x.1,
    succ_power a 3 j x.1,succ_power a 3 j x.2.1,succ_power a 6 j x.1]

theorem linear_seven (x y : Carrier X)
    (e : Work.T06.lift (a ^ 7) x = (2 : ℤ) • y) :
    (H a ^ 7) x = (2 : ℤ) • normal a 8 y + timesV X ((H a ^ 3) (normal a 8 y)) := by
  rw [corrected_power,e,timesT_v,Cuts.cut_power]
  have k : 4*7+Nat.choose 7 2 = 49 := by decide
  have l : 4*8+Nat.choose 8 2 = 60 := by decide
  rw [show (2 : ℤ) • y = ((2 : ℤ) • y.1,(2 : ℤ) • y.2.1,(2 : ℤ) • y.2.2) from rfl]
  simp only [normal,timesT,Prod.smul_mk,Prod.mk_add_mk,
    k,l,smul_zero,map_add,map_nsmul,map_zsmul,succ_power,show (3:ℕ)+3=6 from rfl]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel

#print axioms corrected_power
#print axioms linear_seven

/-- 先に通常類を二等分し、その一組からすべての切断を作る。 -/
theorem linear_section (x y : Carrier X)
    (e : Work.T06.lift (a ^ 7) x = (2 : ℤ) • y) (j : ℕ) :
    (H a ^ (7+j)) x =
      (2 : ℤ) • (H a ^ j) (normal a 8 y) +
        timesV X ((H a ^ (j+3)) (normal a 8 y)) := by
  rw [Nat.add_comm 7 j,pow_add,pow_add]
  change (H a ^ j) ((H a ^ 7) x) =
    _ + timesV X ((H a ^ j) ((H a ^ 3) (normal a 8 y)))
  rw [linear_seven a x y e,map_add,map_zsmul,commutes_v _ (H_pow_t _ _)]

theorem linear_last (y : Carrier X) (h : Work.T06.lift (a ^ 7) y = 0)
    {j : ℕ} (hj : 7 ≤ j) : (H a ^ j) (normal a 8 y) = 0 := by
  have v : (H a ^ 7) (normal a 8 y) = 0 := by
    rw [corrected_power,normal_commute,h]
    simp [normal]
  rw [show j = (j-7)+7 by omega,pow_add]
  change (H a ^ (j-7)) ((H a ^ 7) (normal a 8 y)) = 0
  rw [v,map_zero]

#print axioms linear_section
#print axioms linear_last

end

variable {F : Type} [Field F] (f : K₀ →+* F)

abbrev h₈ : AddMonoid.End (CH (bundle f).Y 8) :=
  letI := charZero_stage f
  c₁ (bundle f) 8 (hyperplane f)

abbrev beforePush (x : Carrier (model f)) : Carrier (bundle f).Y :=
  letI := charZero_stage f
  tau ((chernData (Cotangent.models (Family.proj f))).cap (bundle f))
    (Work.T06.lift (pullB (bundle f) 8) x)

abbrev push : Carrier (bundle f).Y →+ Carrier (model f) :=
  letI := charZero_stage f
  Work.T06.send (chernData (Cotangent.models (Family.proj f))) (bundle f)

/-- j = 0,…,6 は線形空間の次元 6,…,0 に対応する。 -/
def planeValue (y : Carrier (bundle f).Y) (j : ℕ) : Carrier (model f) :=
  push f ((H (h₈ f) ^ j) (normal (h₈ f) 8 y))

theorem push_v (z : Carrier (bundle f).Y) :
    push f (timesV _ z) = timesV _ (push f z) := by
  have := charZero_stage f
  rw [timesT_v,timesT_v,map_zsmul]
  exact congrArg ((-2 : ℤ) • ·) (lift_t _ z)

theorem plane_formula (x : Carrier (model f)) (y : Carrier (bundle f).Y)
    (e : Work.T06.lift (h₈ f ^ 7) (beforePush f x) = (2 : ℤ) • y) (j : ℕ) :
    sectionOp f (7+j) x = (2 : ℤ) • planeValue f y j + timesV _ (planeValue f y (j+3)) := by
  change push f ((H (h₈ f) ^ (7+j)) (beforePush f x)) = _
  rw [linear_section _ _ _ e,map_add,map_zsmul,push_v]
  rfl

theorem plane_last (y : Carrier (bundle f).Y)
    (hy : Work.T06.lift (h₈ f ^ 7) y = 0) {j : ℕ} (hj : 7 ≤ j) :
    planeValue f y j = 0 := by
  rw [planeValue,linear_last _ _ hy hj,map_zero]

section
variable (half : ∀ x, ∃ y, (H₀ f ^ 7) x = (2 : ℤ) • y ∧ (H₀ f ^ 7) y = 0)
include half

private theorem half_eight (x : CH (bundle f).Y 8) :
    ∃ y, (h₈ f ^ 7) x = (2 : ℤ) • y ∧ (h₈ f ^ 7) y = 0 := by
  have := charZero_stage f
  obtain ⟨v,rfl⟩ := reduce_surjective 8 x
  obtain ⟨u,hu,h⟩ := half v
  have r (z : CH (bundle f).Y 0) :
      (h₈ f ^ 7) (reduce 8 z) = reduce 8 ((H₀ f ^ 7) z) :=
    (reduce_line_power (bundle f) (hyperplane f) 8 7 z).symm
  exact ⟨reduce 8 u,by rw [r,hu,map_zsmul],by rw [r,h,map_zero]⟩

private theorem half_all (z : Carrier (bundle f).Y) :
    ∃ y, Work.T06.lift (h₈ f ^ 7) z = (2 : ℤ) • y ∧ Work.T06.lift (h₈ f ^ 7) y = 0 := by
  obtain ⟨a,ha,za⟩ := half_eight f half z.1
  obtain ⟨b,hb,zb⟩ := half_eight f half z.2.1
  obtain ⟨c,hc,zc⟩ := half_eight f half z.2.2
  exact ⟨(a,b,c),Prod.ext ha (Prod.ext hb hc),Prod.ext za (Prod.ext zb zc)⟩

end

/-- 2 から 8 までの一組を選び、範囲外は零とする。 -/
def E (y : Carrier (bundle f).Y) (i : ℕ) : Carrier (model f) :=
  if 2 ≤ i then planeValue f y (i-2) else 0

theorem plane_head (y : Carrier (bundle f).Y) (i : ℕ) (hi : 2 ≤ i) :
    (E f y i).1 = sendAt 8 (bundle f) ((h₈ f ^ (i-2)) y.1) := by
  rw [E,if_pos hi,planeValue,Cuts.cut_power]
  rfl

private theorem family_linear
    (half : ∀ x, ∃ y, (H₀ f ^ 7) x = (2 : ℤ) • y ∧ (H₀ f ^ 7) y = 0)
    (x : Carrier (model f)) :
    ∃ y, Work.T06.lift (h₈ f ^ 7) (beforePush f x) = (2 : ℤ) • y ∧
      Work.T06.lift (h₈ f ^ 7) y = 0 ∧
      (∀ i, 8 < i → E f y i = 0) ∧
      ∀ i, 2 ≤ i → sectionOp f (5+i) x = (2 : ℤ) • E f y i + timesV _ (E f y (i+3)) := by
  obtain ⟨y,hy,zy⟩ := half_all f half (beforePush f x)
  refine ⟨y,hy,zy,?_,?_⟩
  · intro i hi
    rw [E,if_pos (by omega)]
    exact plane_last f y zy (by omega)
  intro i hi
  rw [E,E,if_pos hi,if_pos (by omega),show 5+i=7+(i-2) by omega,
    show i+3-2 = i-2+3 by omega]
  exact plane_formula f x y hy (i-2)

/-- 有限分裂体の全ての入力に対して、三成分で同じ七つの値を使う。 -/
theorem split_linear (x : Carrier (splitModel f)) :
    let g := (Family.inclusion f).comp f
    ∃ y, Work.T06.lift (h₈ g ^ 7) (beforePush g x) = (2 : ℤ) • y ∧
      Work.T06.lift (h₈ g ^ 7) y = 0 ∧
      (∀ i, 8 < i → E g y i = 0) ∧
      ∀ i, 2 ≤ i → splitOp f (5+i) x = (2 : ℤ) • E g y i + timesV _ (E g y (i+3)) :=
  family_linear _ (split_half f) x

theorem closed_linear [IsAlgClosed F] (x : Carrier (model f)) :
    ∃ y, Work.T06.lift (h₈ f ^ 7) (beforePush f x) = (2 : ℤ) • y ∧
      Work.T06.lift (h₈ f ^ 7) y = 0 ∧
      (∀ i, 8 < i → E f y i = 0) ∧
      ∀ i, 2 ≤ i → sectionOp f (5+i) x = (2 : ℤ) • E f y i + timesV _ (E f y (i+3)) :=
  family_linear _ (closed_half f) x

#print axioms plane_head
#print axioms split_linear
#print axioms closed_linear

end H4.Stacks433.Two.Ground.Split
end
