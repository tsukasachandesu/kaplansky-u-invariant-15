import H4EulerNormalize
import H4EulerActual

/-!
# 補正群の中で第 1・第 2 Chern 作用を構成する

重みを保存する和と差、および切断塔に一段を加える操作だけを使う。
全次数の作用素の閉性や、補正 Chow 群の核に関する主張は仮定しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
open H4.Generic.IncidenceChart H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Stacks433.B.TwoGeneration H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Euler
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
section

local notation "X" => Gr.fiber

variable {R : Type} [CommRing R] (F : R →+* AddMonoid.End (CH X 8))

/-- 同じ重みの全ての切断塔について、第 0 成分と一次成分を指定する。 -/
def Coefficients (n : ℕ) (x y : R) : Prop :=
  ∀ c : Cuts.Stage, ∃ w ∈ fiberGroup.M (Cuts.weight c + n),
    w.1 = F x (Cuts.value c).1 ∧
    w.2.1 = F x (Cuts.value c).2.1 + F y (Cuts.value c).1

namespace Coefficients
variable {F} {n : ℕ} {x y x' y' : R}

theorem add (e : Coefficients F n x y) (d : Coefficients F n x' y') :
    Coefficients F n (x+x') (y+y') := by
  intro c
  obtain ⟨z,hz,ez,tz⟩ := e c
  obtain ⟨w,hw,ew,tw⟩ := d c
  refine ⟨z+w,(fiberGroup.M _).add_mem hz hw,?_,?_⟩
  · simp only [Prod.fst_add,ez,ew,map_add]
    rfl
  simp only [Prod.fst_add,Prod.snd_add,tz,tw,map_add]
  exact add_add_add_comm _ _ _ _

theorem sub (e : Coefficients F n x y) (d : Coefficients F n x' y') :
    Coefficients F n (x-x') (y-y') := by
  intro c
  obtain ⟨z,hz,ez,tz⟩ := e c
  obtain ⟨w,hw,ew,tw⟩ := d c
  refine ⟨z-w,(fiberGroup.M _).sub_mem hz hw,?_,?_⟩
  · simp only [Prod.fst_sub,ez,ew,map_sub]
    rfl
  simp only [Prod.fst_sub,Prod.snd_sub,tz,tw,map_sub]
  exact add_sub_add_comm _ _ _ _

theorem scale (e : Coefficients F n x y) (k : ℕ) :
    Coefficients F n (↑k*x) (↑k*y) := by
  intro c
  obtain ⟨z,hz,ez,tz⟩ := e c
  refine ⟨k • z,(fiberGroup.M _).toAddSubgroup.nsmul_mem hz k,?_,?_⟩
  · rw [← nsmul_eq_mul,map_nsmul]
    exact congrArg (k • ·) ez
  rw [← nsmul_eq_mul,← nsmul_eq_mul,map_nsmul,map_nsmul]
  exact (congrArg (k • ·) tz).trans (smul_add k (F x (Cuts.value c).2.1) (F y (Cuts.value c).1))

theorem factor (i : ℕ) (ex : F x = q i) (ey : F y = actual.linear i) :
    Coefficients F i x y := by
  intro c
  have h := (Cuts.value_spec (Cuts.step c i)).1
  rw [Cuts.step_weight] at h
  refine ⟨_,h,?_⟩
  rw [← one_step,ex,ey]
  exact ⟨rfl,rfl⟩

theorem step (e : Coefficients F n x y) (i : ℕ) (ex : F x' = q i)
    (ey : F y' = actual.linear i) :
    Coefficients F (n+i) (x*x') (x*y'+y*x') := by
  intro c
  obtain ⟨z,hz,ez,tz⟩ := e (Cuts.step c i)
  rw [Cuts.step_weight,show Cuts.weight c + i + n = Cuts.weight c + ↑(n+i : ℕ) by omega] at hz
  refine ⟨z,hz,?_,?_⟩
  · rw [ez,← one_step,map_mul,ex]
    rfl
  rw [tz,← one_step,map_mul,map_add,map_mul,map_mul,ex,ey]
  change F x (q i (Cuts.value c).2.1 + actual.linear i (Cuts.value c).1) +
    F y (q i (Cuts.value c).1) = F x (q i (Cuts.value c).2.1) +
    (F x (actual.linear i (Cuts.value c).1) + F y (q i (Cuts.value c).1))
  rw [map_add,add_assoc]

end Coefficients

variable (a : ℕ → R) (ha : ∀ i, F (a i) = q i)
    (hd : ∀ i, F (firstPolynomial a i) = actual.linear i)
include ha hd

private theorem single (i : ℕ) : Coefficients F i (a i) (firstPolynomial a i) :=
  Coefficients.factor i (ha i) (hd i)

private theorem double (i j : ℕ) :
    Coefficients F (i+j) (a i*a j) (a i*firstPolynomial a j + firstPolynomial a i*a j) :=
  (single F a ha hd i).step j (ha j) (hd j)

theorem change_one : Coefficients F 4 (y1 a) (dy1 a) := by
  have h := ((double F a ha hd 1 3).sub (double F a ha hd 2 2)).scale 3
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem change_two : Coefficients F 5 (y2 a) (dy2 a) := by
  have u := ((double F a ha hd 1 1).step 3 (ha 3) (hd 3)).scale 2
  have h := (((u.add (double F a ha hd 1 4)).sub ((double F a ha hd 2 3).scale 4)).add
    ((single F a ha hd 5).scale 3))
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem tail_one : ∃ d, Coefficients F 7 (z1 a) d :=
  ⟨_,((((double F a ha hd 1 1).step 5 (ha 5) (hd 5)).add
    ((double F a ha hd 1 3).step 3 (ha 3) (hd 3))).add (double F a ha hd 1 6)).add
      (double F a ha hd 2 5)⟩

theorem tail_two : ∃ d, Coefficients F 8 (z2 a) d :=
  ⟨_,(((double F a ha hd 1 1).step 6 (ha 6) (hd 6)).add
    ((double F a ha hd 1 3).step 4 (ha 4) (hd 4))).add (double F a ha hd 2 6)⟩

#print axioms change_one
#print axioms change_two
#print axioms tail_one
#print axioms tail_two
end

/-
## 切断による作用を v と v² の倍数だけ変更する

一次項を補正した代表の一次係数を、二次項の計算にも使う。
v² で最後の差を除いても、指定した次数の補正群にとどまる。
-/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section
variable {P : Scheme.{0}} {R : Type} [CommRing R] (F : R →+* AddMonoid.End (CH P 8))

private theorem adjust_eq (u : AddMonoid.End (CH P 0)) (a b y dy z : R)
    (x w t : Carrier P)
    (wy : w.1 = F y x.1)
    (wd : w.2.1 = F y x.2.1 + F dy x.1)
    (tz : t.1 = F z x.1) :
    multiply u (F (a - 2*y)) (F (b - 2*dy - 4*z)) x =
      multiply u (F a) (F b) x + timesV P w - timesV P (timesV P t) := by
  have sub (d e : R) (n : ℕ) (v : CH P 8) : F (d - ↑n*e) v = F d v - n • F e v := by
    rw [← nsmul_eq_mul,map_sub,map_nsmul]
    rfl
  have e1 (v : CH P 8) : F (a - 2*y) v = F a v - 2 • F y v := by simpa using sub a y 2 v
  have e2 : F (b - 2*dy - 4*z) x.1 = F b x.1 - 2 • F dy x.1 - 4 • F z x.1 := by
    have h : F (b - 2*dy - 4*z) x.1 = F (b - 2*dy) x.1 - 4 • F z x.1 := by
      simpa using sub (b - 2*dy) z 4 x.1
    rw [h]
    exact congrArg (· - 4 • F z x.1) (by simpa using sub b dy 2 x.1)
  rw [Truncated.square]
  let q := mod8End u
  change (q x.1,q x.2.1 + F (a - 2*y) x.1,
      q x.2.2 + F (a - 2*y) x.2.1 + F (b - 2*dy - 4*z) x.1) =
    (q x.1+0-0,q x.2.1 + F a x.1 + (-2 : ℤ) • w.1 - 0,
      q x.2.2 + F a x.2.1 + F b x.1 + (-2 : ℤ) • w.2.1 - (4 : ℤ) • t.1)
  rw [e1,e1,e2,wy,wd,tz]
  simp only [neg_smul,show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl,natCast_zsmul,Prod.mk.injEq]
  exact ⟨by abel,by abel,by abel⟩

end

section
variable {R : Type} [CommRing R] (F : R →+* AddMonoid.End (CH Gr.fiber 8))

theorem amend (i : ℕ) (a b y dy z : R)
    (ha : F a = actual.linear i) (hb : F b = actual.quadratic i)
    (cy : Coefficients F (i+3) y dy) (cz : ∃ u, Coefficients F (i+6) z u)
    (c : Cuts.Stage) :
    multiply (Q i) (F (a - 2*y)) (F (b - 2*dy - 4*z)) (Cuts.value c) ∈
      fiberGroup.M (Cuts.weight c + i) := by
  obtain ⟨w,hw,wy,wd⟩ := cy c
  obtain ⟨u,h⟩ := cz
  obtain ⟨t,ht,tz,_⟩ := h c
  let d := Cuts.weight c + (i : ℤ)
  rw [show Cuts.weight c + ↑(i+3 : ℕ) = d+3 by unfold d; omega] at hw
  rw [show Cuts.weight c + ↑(i+6 : ℕ) = d+3+3 by unfold d; omega] at ht
  have base := (Cuts.value_spec (Cuts.step c i)).1
  rw [Cuts.step_weight,← one_step] at base
  rw [adjust_eq (P:=Gr.fiber) F (Q i) a b y dy z _ _ _ wy wd tz,ha,hb]
  exact (fiberGroup.M d).sub_mem ((fiberGroup.M d).add_mem base (fiberGroup.v_mem d hw))
    (fiberGroup.v_mem d (fiberGroup.v_mem (d+3) ht))

theorem amend_generator (i : ℕ) (a b y dy z : R)
    (ha : F a = actual.linear i) (hb : F b = actual.quadratic i)
    (cy : Coefficients F (i+3) y dy) (cz : ∃ u, Coefficients F (i+6) z u)
    (W : Source Gr.scalar) :
    multiply (Q i) (F (a - 2*y)) (F (b - 2*dy - 4*z)) (fiberGroup.gen W) ∈
      fiberGroup.M (Corrected.codim W + i) := by
  let c : Cuts.Stage := ⟨W,[]⟩
  have e : Cuts.value c = fiberGroup.gen W := basic (chernData D5.genericModels) W
  have wt : Cuts.weight c = Corrected.codim W := by simp [Cuts.weight,c]
  rw [← e,← wt]
  exact amend F i a b y dy z ha hb cy cz c

#print axioms amend
#print axioms amend_generator
end

/-
## 一般ファイバー上の第 1・第 2 Chern 作用を根の補正にそろえる

射影閉包による作用に切断塔の v 倍と v² 倍を加える。
高次の作用は変更しない。Chow 群への積の導入も分裂の仮定も不要である。
-/

theorem actual_quadratic (i : ℕ) :
    actual.quadratic i = secondPolynomial 6 q i := by
  rw [funext quotient_series]
  exact cuts_quadratic Six.space Six.line Six.charts D5.genericModels i

abbrev momentRing := EulerGeometry.generated q q
instance moment_comm : IsMulCommutative momentRing := generated_comm q q q_comm q_comm q_comm

open scoped IsMulCommutative

abbrev opMap : momentRing →+* AddMonoid.End (CH Gr.fiber 8) := momentRing.subtype
abbrev moments : ℕ → momentRing := genLeft q q

theorem moments_zero : moments 0 = 1 := by
  apply Subtype.ext
  change q 0 = 1
  rw [quotient_series]
  exact DFunLike.ext _ _ (normalized Six.space Six.line Six.charts.fibers).2

theorem char_eight : (8 : momentRing) = 0 := by
  apply Subtype.ext
  change (8 : AddMonoid.End (CH Gr.fiber 8)) = 0
  apply AddMonoidHom.ext
  intro x
  change (8 : ℕ) • x = 0
  rw [← natCast_zsmul]
  exact multiple_zero 8 x

theorem first_value (i : ℕ) : opMap (firstPolynomial moments i) = actual.linear i := by
  exact (first_lift opMap moments q (fun _ => rfl) i).trans (actual_linear i).symm

private theorem second_lift {R S : Type} [Ring R] [Ring S] (φ : R →+* S)
    (a : ℕ → R) (b : ℕ → S) (e : ∀ j, φ (a j) = b j) (i : ℕ) :
    φ (secondPolynomial 6 a i) = secondPolynomial 6 b i := by
  rw [second_map,show φ ∘ a = b from funext e]

theorem second_value (i : ℕ) : opMap (secondPolynomial 6 moments i) = actual.quadratic i := by
  exact (second_lift opMap moments q (fun _ => rfl) i).trans (actual_quadratic i).symm

theorem one_mem (W : Source Gr.scalar) :
    multiply (Q 1) (opMap (moments 1^4)) (opMap (4*moments 1^7)) (fiberGroup.gen W) ∈
      fiberGroup.M (Corrected.codim W + ↑(1 : ℕ)) := by
  have h := amend_generator opMap 1 _ _ (y1 moments) (dy1 moments) (z1 moments)
    (first_value 1) (second_value 1)
    (change_one opMap moments (fun _ => rfl) first_value)
    (tail_one opMap moments (fun _ => rfl) first_value) W
  rw [linear_one,quadratic_one moments moments_zero char_eight] at h
  exact h

theorem two_mem (W : Source Gr.scalar) :
    multiply (Q 2) (opMap (firstNewton moments)) (opMap (newtonQ moments)) (fiberGroup.gen W) ∈
      fiberGroup.M (Corrected.codim W + ↑(2 : ℕ)) := by
  have h := amend_generator opMap 2 _ _ (y2 moments) (dy2 moments) (z2 moments)
    (first_value 2) (second_value 2)
    (change_two opMap moments (fun _ => rfl) first_value)
    (tail_two opMap moments (fun _ => rfl) first_value) W
  rw [linear_two,quadratic_two moments moments_zero char_eight] at h
  exact h

def rootLinear : ℕ → momentRing
  | 1 => moments 1^4
  | 2 => firstNewton moments
  | i => firstPolynomial moments i

def rootQuadratic : ℕ → momentRing
  | 1 => 4*moments 1^7
  | 2 => newtonQ moments
  | i => secondPolynomial 6 moments i

def rootOperators : Operators fiberTerms Q where
  linear i := opMap (rootLinear i)
  quadratic i := opMap (rootQuadratic i)
  on_gen i hi b W hw h := by
    by_cases e : i = 1
    · subst i; exact one_mem W
    by_cases f : i = 2
    · subst i; exact two_mem W
    have l : rootLinear i = firstPolynomial moments i := by
      unfold rootLinear
      split <;> first | rfl | contradiction
    have t : rootQuadratic i = secondPolynomial 6 moments i := by
      unfold rootQuadratic
      split <;> first | rfl | contradiction
    rw [l,t,first_value,second_value]
    exact actual.on_gen i hi b W hw h

private theorem same_mod_two {Y : Scheme.{0}} (a b c : AddMonoid.End (CH Y 8))
    (eq : a = b + 2*c) : onTwo a = onTwo b := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := reduce_surjective 2 y
  rw [onTwo_reduce,onTwo_reduce,eq]
  change B.residue 2 (by decide) (b (reduce 8 x) + 2 • c (reduce 8 x)) = _
  rw [map_add,map_nsmul,two_nsmul,← two_zsmul,multiple_zero,add_zero]

theorem unchanged (i : ℕ) : onTwo (rootOperators.linear i) = onTwo (actual.linear i) := by
  symm
  rw [← first_value]
  have d : ∃ y, firstPolynomial moments i = rootLinear i + 2*y := by
    unfold rootLinear
    split
    · exact ⟨_,sub_eq_iff_eq_add.mp (linear_one moments)⟩
    · exact ⟨_,sub_eq_iff_eq_add.mp (linear_two moments)⟩
    · exact ⟨0,by rw [mul_zero,add_zero]⟩
  obtain ⟨y,hy⟩ := d
  exact same_mod_two _ _ (opMap y) (by rw [hy]; rfl)

theorem root_first : FirstOnUnit rootOperators := by
  intro i hi bd
  rw [unchanged]
  exact first i hi bd

theorem root_slide : Slide rootOperators := by
  intro n x h i j hi hj bd
  rw [unchanged]
  exact slide h i j hi hj bd

#check rootOperators
#print axioms rootOperators
#print axioms root_first
#print axioms root_slide

end H4.Stacks433.Two.Euler
end
