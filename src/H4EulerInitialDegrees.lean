import H4EulerIndexRange

/-!
# 初期体での二つの読み取りを整数の交点次数で測る

各交点次数は 64 の倍数。第 8 行の 4 を法とする値には
Q₃ Q₄ Q₅ Q₆ Q₇ の試験だけが寄与する。Chow 群での除算は使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
namespace H4.Stacks433.Two.Ground.Rational
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
open PointCut H4.Work.T09 Direct TopNumbers H4.FlagTests H4.Initial Kaplansky
attribute [local instance] noethStage stageIntegral rootsChar IndexDegree.model_proper

local notation "ι₀" => RingHom.id K₀
local notation "C₀" => CH (model ι₀) 0

def testDegree (x : C₀) (j : Fin 20) : ℤ :=
  numerator ι₀ (dualFactors j) (TopNumbers.select ι₀ (Direct.index j).1 x)

theorem testDegree_initial (x : C₀) (j : Fin 20) : (64 : ℤ) ∣ testDegree x j := by
  have := charZero_stage ι₀
  obtain ⟨hf,hr,_⟩ := Kap15.Index.cliffordEven_finrank_and_center (n:=7) (coeff ι₀) (coeff_ne ι₀)
  have : Nontrivial (EvenAlg (coeff ι₀)) :=
    Module.nontrivial_of_finrank_pos (R:=K₀) (by rw [hr]; positivity)
  have : NoZeroDivisors (EvenAlg (coeff ι₀)) := Kap15.Seed.generic_even_division 15
  have hi : IndexBound K₀ 7 (EvenAlg (coeff ι₀)) := .division (le_refl 7) hr
  exact IndexDegree.model_degree ι₀ _ hi
    (applyList (Q ι₀) (dualFactors j) (TopNumbers.select ι₀ (Direct.index j).1 x))

private theorem read_int (x : C₀) (i : Fin 20) :
    reading ι₀ i (reduce 8 x) =
      (↑(((weights i).map (fun t => t.1 * measure ι₀ t.2 x)).sum) : ZMod 8) := by
  rw [← split_measure,reading,AddMonoidHom.comp_apply,restriction8,mod8_reduce,
      Direct.read,splitTests,extract_dual,modEight_reduce]
  rfl

private theorem val_four (n : ℤ) : (n : ZMod 8).val % 4 = 0 ↔ (4:ℤ) ∣ n := by
  rw [show ∀ z : ZMod 8, z.val % 4 = 0 ↔ (2:ℤ) • z = 0 by decide,
      zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (8:ℤ) ∣ 2*n ↔ _
  omega

theorem initial_two (x : C₀) :
    (reading ι₀ 2 (reduce 8 x)).val % 4 = 0 ↔
      (128:ℤ) ∣ testDegree x 2 + testDegree x 4 + testDegree x 5 := by
  rw [read_int,val_four]
  unfold testDegree
  simp only [← scaled_measure]
  let m := fun j => measure ι₀ j x
  change (4:ℤ) ∣ 97*m 2 + (-84*m 3 + (2*m 4 + (-31*m 5 + (84*m 6 + (-28*m 7 + 0))))) ↔
    (128:ℤ) ∣ 32*m 2 + 64*m 4 + 32*m 5
  omega

def eightCorrection (x : C₀) : ℤ :=
  testDegree x 10 + testDegree x 12 + testDegree x 16 + testDegree x 17 + testDegree x 18

private theorem eight_sum (x : C₀) :
    (256:ℤ) ∣ 32 * ((weights 8).map (fun t => t.1 * measure ι₀ t.2 x)).sum -
      (slice ι₀ x + 2 * eightCorrection x) := by
  have hd (j : Fin 20) : (64:ℤ) ∣ Direct.scale (dualFactors j) * measure ι₀ j x := by
    rw [scaled_measure]
    exact testDegree_initial x j
  let m := fun j => measure ι₀ j x
  have h10 : (64:ℤ) ∣ 32*m 10 := hd 10
  have h16 : (64:ℤ) ∣ 32*m 16 := hd 16
  have h17 : (64:ℤ) ∣ 16*m 17 := hd 17
  have h18 : (64:ℤ) ∣ 16*m 18 := hd 18
  rw [show slice ι₀ x = testDegree x 9 by rfl]
  unfold eightCorrection testDegree
  simp only [← scaled_measure]
  change (256:ℤ) ∣ 32 * (-32*m 8 + (25*m 9 + (-722*m 10 + (1776*m 11 +
    (1769*m 12 + (-1944*m 13 + (-24*m 14 + (344*m 15 + (-258*m 16 +
    (21*m 17 + (-771*m 18 + (320*m 19 + 0)))))))))))) -
    (32*m 9 + 2 * (32*m 10 + 16*m 12 + 32*m 16 + 16*m 17 + 16*m 18))
  omega

theorem initial_eight (x : C₀) :
    reading ι₀ 8 (reduce 8 x) = 0 ↔
      (256:ℤ) ∣ slice ι₀ x + 2 * eightCorrection x := by
  rw [read_int,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := eight_sum x
  norm_num only [Nat.cast_ofNat]
  omega

theorem initial_eight_four (x : C₀) :
    (reading ι₀ 8 (reduce 8 x)).val % 4 = 0 ↔ (128:ℤ) ∣ slice ι₀ x := by
  rw [read_int,val_four]
  have h := eight_sum x
  have hd : (64:ℤ) ∣ eightCorrection x :=
    dvd_add (dvd_add (dvd_add (dvd_add (testDegree_initial x 10) (testDegree_initial x 12))
      (testDegree_initial x 16)) (testDegree_initial x 17)) (testDegree_initial x 18)
  omega

/-- 任意の二倍の組では、二つの合同式を一つの交点次数だけで判定できる。 -/
theorem twice_test (y : CH (model ι₀) 8) (z : C₀) :
    ((reading ι₀ 2 (2 • y)).val % 4 = 0 ∧ reading ι₀ 8 (2 • reduce 8 z) = 0) ↔
      (128:ℤ) ∣ slice ι₀ z := by
  rw [map_nsmul,map_nsmul,← initial_eight_four]
  exact (show ∀ a b : ZMod 8, a.val % 2 = 0 →
    ((2 • a).val % 4 = 0 ∧ 2 • b = 0 ↔ b.val % 4 = 0) by decide) _ _
      (tower_even Reached.base (by decide) y)

/-- 一般の Chow 類では両成分の偶性だけから第 8 行の消滅は出ない。 -/
theorem twice_eighth_ne :
    reading ι₀ 8 (2 • reduce 8 (Q ι₀ 8 (basePoint ι₀))) ≠ 0 := by
  intro h
  have bad := (twice_test 0 (Q ι₀ 8 (basePoint ι₀))).mp ⟨by simp,h⟩
  rw [slice_eighth] at bad
  omega

open H4.CommonField H4.Stacks433.Two

private theorem read_of_h {x y : CH (model ι₀) 8} (e : Initial.h 8 x = Initial.h 8 y)
    (i : Fin 20) : reading ι₀ i x = reading ι₀ i y := by
  obtain ⟨τ⟩ := H4.CommonField.generic
  have eq := congrArg (fromGeneric τ 8) e
  rw [generic_square,generic_square] at eq
  unfold reading
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    ← read_closed ι₀ (H4.CommonField.root τ),← read_closed ι₀ (H4.CommonField.root τ),eq]

/-- 二倍であることは一般ファイバーで示せばよい。初期体上の二等分は不要。 -/
theorem generic_half (x : CH (model ι₀) 8) :
    ρ₂ (Initial.h 8 x) = 0 ↔
    ∃ z : C₀, Initial.h 8 x = 2 • Initial.h 8 (reduce 8 z) ∧
      (reading ι₀ 2 x).val % 4 = 0 ∧
      (reading ι₀ 8 x = 0 ↔ (128:ℤ) ∣ slice ι₀ z) := by
  constructor
  · intro hx
    obtain ⟨w,hw⟩ := reduce_surjective 8 (Initial.h 8 x)
    rw [← hw,ρ₂,H4.Stacks433.B.residue_reduce] at hx
    obtain ⟨v,hv⟩ := (reduce_exact 2 w).mp hx
    obtain ⟨u,hu⟩ := h_onto 8 (reduce 8 v)
    obtain ⟨z,rfl⟩ := reduce_surjective 8 u
    have e : Initial.h 8 x = 2 • Initial.h 8 (reduce 8 z) := by
      rw [hu,← hw,hv,map_zsmul,two_zsmul,two_smul]
    refine ⟨z,e,?_⟩
    rw [← map_nsmul] at e
    rw [read_of_h e 2,read_of_h e 8]
    have h₂ := (show ∀ a : ZMod 8, a.val % 2 = 0 → (2 • a).val % 4 = 0 by decide)
      _ (tower_even Reached.base (i:=2) (by decide) (reduce 8 z))
    rw [← map_nsmul] at h₂
    exact ⟨h₂,(and_iff_right h₂).symm.trans (twice_test _ _)⟩
  · rintro ⟨z,e,_⟩
    rw [e,two_smul,← two_zsmul]
    exact H4.Stacks433.B.residue_zero 2 (by decide) _

#check initial_two
#check initial_eight
#check twice_test
#check twice_eighth_ne
#check generic_half
#print axioms testDegree_initial
#print axioms initial_two
#print axioms initial_eight
#print axioms initial_eight_four
#print axioms twice_test
#print axioms twice_eighth_ne
#print axioms generic_half

end H4.Stacks433.Two.Ground.Rational
end

/- 通常の Gr の射影空間の積での係数計算

H ↦ H + t H⁴ の展開を使う。次数 2 の係数 (11, 2) を (a,b) とし、
次数 5, 8 の順序は I5, I8 と同じ。以下は整数上の恒等式だけを扱う。
-/
namespace H4.Work.T09.GrNumbers

def firstOfTwo (a b : ℤ) : Fin 7 → ℤ := ![0,0,0,0,a,0,2*b]

def secondOfTwo (a b : ℤ) : Fin 14 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,a,b]

def firstOfFive (u : Fin 7 → ℤ) : Fin 14 → ℤ :=
  ![0,u 0,2*u 1,u 1,0,0,2*u 3,u 2,4*u 4,0,u 3,0,2*u 4,5*u 6]

/-- 余次元 5 の一次項は最後の偶奇を変えない。 -/
theorem odd8_first (v : Fin 14 → ℤ) (u : Fin 7 → ℤ) :
    odd8 (v + firstOfFive u) = odd8 v + 2 * (u 1 + 2 * u 4) := by
  simp [odd8,firstOfFive]
  ring

/-- 一次・二次の法 2 の値を固定した全ての整数代表で残る一つの偶奇。
五つの特性数の和を 4 で測っても同じ偶奇になる。 -/
theorem residual_parity (a b : ℤ) (u : Fin 7 → ℤ) (v : Fin 14 → ℤ) :
    let y := firstOfTwo a b + 2 • u
    let z := secondOfTwo a b + 2 • v
    (2 ∣ a + sum5 y) ∧
    (8 ∣ Z z + 4*(a-b) ↔ 2 ∣ odd8 v) ∧
    (4 ∣ odd8 (I8 a b y z) ↔ 2 ∣ odd8 v) := by
  simp [firstOfTwo,secondOfTwo,sum5,Z,odd8,I8,two_smul]
  omega

#check residual_parity
#print axioms odd8_first
#print axioms residual_parity

end H4.Work.T09.GrNumbers
