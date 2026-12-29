import H4TowerDeltaNumbers

/-! # 補正核の検査を余次元 2・5・8 の整数に分解する -/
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
set_option maxHeartbeats 600000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]


open Kaplansky
open H4.Generic.Cycles.Low
open H4.Work.T09.Direct TowerNine PointCut H4.Stacks433.EulerGeometry
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

def checks (k : ℤ) : Prop :=
  (∀ W : Source (proj f), Corrected.codim W = 2 → B.gap W ≤ 6 →
    (256:ℤ) ∣ k * differenceNumber f W) ∧
  (∀ W : Source (proj f), Corrected.codim W = 5 → B.gap W ≤ 3 →
    (128:ℤ) ∣ k * sourceFirst f W) ∧
  (∀ x : model f, pointCodim x = 8 → (64:ℤ) ∣ k * adjusted f (prime 0 x))

private theorem scale_read (n : ℤ) (z : CH (model f) 0) :
    (n : ZMod 8) * reading f 8 (reduce 8 z) = 0 ↔ (256:ℤ) ∣ n * adjusted f z := by
  rw [reading_int,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num only [Nat.cast_ofNat]
  let a := (splitTests f).D 8 (restriction f 0 z)
  have e : (256:ℤ) ∣ adjusted f z - 32*a := by
    have h := adjusted_mod f z
    unfold a
    omega
  have h := dvd_mul_of_dvd_right e n
  rw [mul_sub, mul_left_comm n 32] at h
  change (8:ℤ) ∣ n*a ↔ _
  rw [show (8:ℤ) ∣ n*a ↔ (256:ℤ) ∣ 32*(n*a) from
    (mul_dvd_mul_iff_left (by decide : (32:ℤ) ≠ 0) (b:=8) (c:=n*a)).symm]
  exact ⟨fun ha => (dvd_sub_left ha).mp h,fun hb => (dvd_sub_right hb).mp h⟩

local notation "termsF" => D5.terms @D5.allModels f

private theorem five_read (k : ℤ) (W : Source (proj f)) (hw : Corrected.codim W = 5) :
    (k : ZMod 8) * (2 * reading f 8 ((termsF) W).1) = 0 ↔
      (128:ℤ) ∣ k * sourceFirst f W := by
  rw [first_source f W hw,← (corrections f W).1,← mul_assoc,mul_comm (k:ZMod 8) 2,
    ← Int.cast_ofNat (R:=ZMod 8) (n:=2),← Int.cast_mul,scale_read,mul_assoc]
  exact mul_dvd_mul_iff_left (b:=128) (by decide : (2:ℤ) ≠ 0)

private theorem eight_read (k : ℤ) (x : model f) :
    (k : ZMod 8) * (2 * reading f 8 ((-2:ℤ) • prime 8 x)) = 0 ↔
      (64:ℤ) ∣ k * adjusted f (prime 0 x) := by
  have h : prime 8 x = reduce 8 (prime 0 x) := rfl
  rw [h,map_zsmul,zsmul_eq_mul,← mul_assoc,← mul_assoc,← Int.cast_ofNat (R:=ZMod 8) (n:=2),
    ← Int.cast_mul,← Int.cast_mul,scale_read]
  rw [show k*2*(-2)*adjusted f (prime 0 x) = -4*(k*adjusted f (prime 0 x)) by ring]
  omega

private theorem tail_test {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of F)}
    (u : Terms p) (r : Resolution p) (a : CH P 8 →+ ZMod 8) :
    (∀ y ∈ (corrected u).M 5, a y.2.1 = 0) ↔
    (∀ W : Source p, Corrected.codim W = 5 → a (u W).1 = 0) ∧
    (∀ x : P, pointCodim x = 8 → a ((-2 : ℤ) • prime 8 x) = 0) := by
  let C := corrected u
  let b : Carrier P →+ ZMod 8 := a.comp ((AddMonoidHom.fst _ (CH P 8)).comp (AddMonoidHom.snd (CH P 8) _))
  constructor
  · intro all
    constructor
    · intro W hw
      exact all (C.gen W) (Submodule.subset_span ⟨W,0,by decide,by simpa using hw,by simp [C]⟩)
    intro x hx
    have hm : prime 8 x ∈ Corrected.chow P 8 := AddSubgroup.subset_closure ⟨x,hx,rfl⟩
    obtain ⟨w,hw⟩ := (reduction u).surjective r 8 ⟨_,hm⟩
    change w.val.1 = prime 8 x at hw
    rw [← hw]
    exact all (C.v w.val) (C.v_mem 5 w.property)
  rintro ⟨five,eight⟩
  suffices incl : (C.M 5).toAddSubgroup ≤ b.ker from fun _ h => incl h
  refine C.M_le 5 _ five ?_
  rintro _ ⟨y,hy,rfl⟩
  let φ : CH P 8 →+ ZMod 8 := AddMonoidHom.mk' (fun z => a ((-2:ℤ) • z))
    (by intros; simp [map_zsmul,zsmul_eq_mul,add_comm])
  have sub : Corrected.chow P 8 ≤ φ.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x,hx,rfl⟩
    exact eight x hx
  have mem : y.1 ∈ Corrected.chow P 8 := (reduction u).red_mem 8 hy
  exact sub mem

/-- 数値の判定には、任意の補正類の持ち上げも主因子の検査も残らない。 -/
theorem kernel_checks (k : ℤ) :
    (∀ y : Family.M₂ (@D5.terms @D5.allModels) f, y.val.1 = 0 →
      (k : ZMod 8) * reading f 8 y.val.2.2 = 0) ↔ checks f k := by
  have := charZero_stage f
  rw [kernel_numbers,checks,and_comm]
  refine and_congr Iff.rfl ?_
  let a : CH (model f) 8 →+ ZMod 8 := AddMonoidHom.mk'
    (fun z => (k : ZMod 8) * (2 * reading f 8 z)) (by intros; rw [map_add,mul_add,mul_add])
  refine (tail_test (termsF) (resolve f) a).trans ?_
  apply and_congr
  · constructor
    · exact fun h W hw _ => (five_read f k W hw).mp (h W hw)
    intro h W hw
    by_cases hg : B.gap W ≤ 3
    · exact (five_read f k W hw).mpr (h W hw hg)
    have e : ((termsF) W).1 = 0 := B.first_zero (D5.allModels f) W (by omega)
    rw [e,map_zero]
  exact forall_congr' fun x => forall_congr' fun _ => eight_read f k x

theorem flag_checks :
    checks f 2 ↔
      (∀ W : Source (proj f), Corrected.codim W = 2 → B.gap W ≤ 6 →
        (128:ℤ) ∣ differenceNumber f W) ∧
      (∀ W : Source (proj f), Corrected.codim W = 5 → B.gap W ≤ 3 →
        (64:ℤ) ∣ sourceFirst f W) := by
  constructor
  · rintro ⟨two,five,_⟩
    exact ⟨fun W hw hg => by have := two W hw hg; omega,
      fun W hw hg => by have := five W hw hg; omega⟩
  rintro ⟨two,five⟩
  exact ⟨fun W hw hg => by have := two W hw hg; omega,
    fun W hw hg => by have := five W hw hg; omega,
    fun x _ => by have := adjusted_32 f (prime 0 x); omega⟩

#check kernel_checks
#check flag_checks
#print axioms kernel_checks
#print axioms flag_checks
end H4.Stacks433.TowerDelta
end
