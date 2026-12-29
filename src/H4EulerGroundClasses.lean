import H4EulerGroundDegrees
import H4EulerComparison

/-!
# 整数の通常類と二つの補正を同じ切断から得る

基本類で一度だけ七乗の半分を選び、余次元 2 から 8 まで共通に使う。
有限分裂体でも代数閉体でも、二つの補正はこの整数類に相対接束を作用させて決める。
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
set_option maxHeartbeats 320000

attribute [local instance] noethStage stageIntegral rootsChar

section
variable {X : Scheme.{0}} {m : ℤ} (c : ℕ → AddMonoid.End (CH X m))

/-- 作用の各係数が余次元を添字だけ上げれば、補正の次数は 3 と 6 になる。 -/
theorem todd_degree
    (a : ∀ i {n : ℕ} {x : CH X m}, x ∈ degree X m n → c i x ∈ degree X m (n+i))
    {d : ℕ} {x : CH X m} (hx : x ∈ degree X m d) :
    Todd.t c x ∈ degree X m (d+3) ∧ Todd.t2 c x ∈ degree X m (d+6) := by
  have cubic {e : ℕ} {y : CH X m} (hy : y ∈ degree X m e) :
      Todd.s3 c y ∈ degree X m (e+3) := by
    let A := degree X m (e+3)
    simp only [Todd.s3,pow_succ,pow_zero,one_mul]
    exact A.add_mem (A.sub_mem (a 1 (a 1 (a 1 hy))) (A.nsmul_mem (a 1 (a 2 hy)) 3))
      (A.nsmul_mem (a 3 hy) 3)
  refine ⟨(degree _ _ _).neg_mem (cubic hx),?_⟩
  let A := degree X m (d+6)
  have pair : Todd.pairCubes c x ∈ A := by
    simp only [Todd.pairCubes,pow_succ,pow_zero,one_mul]
    have b₁ := A.sub_mem (a 2 (a 2 (a 2 hx))) (A.nsmul_mem (a 1 (a 2 (a 3 hx))) 3)
    have b₂ := A.add_mem b₁ (A.nsmul_mem (a 3 (a 3 hx)) 3)
    have b₃ := A.add_mem b₂ (A.nsmul_mem (a 1 (a 1 (a 4 hx))) 3)
    have b₄ := A.sub_mem b₃ (A.nsmul_mem (a 2 (a 4 hx)) 3)
    exact A.add_mem (A.sub_mem b₄ (A.nsmul_mem (a 1 (a 5 hx)) 3)) (A.nsmul_mem (a 6 hx) 3)
  simp only [Todd.t2,pow_two]
  exact A.sub_mem (A.nsmul_mem pair 7) (A.nsmul_mem (cubic (cubic hx)) 3)
end

open H4.Stacks433.Two.Universal

section
variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [Smooth p] (B : Source p)

/-- 相対接束から定数項以外の二成分も決める。 -/
def correctedClass : CH B.Y 0 →+ Carrier B.Y :=
  (tau ((chernData (Cotangent.models p)).cap B)).comp
    ((constTerm B.Y).comp (reduce 8))

theorem corrected_degree {d : ℕ} {x : CH B.Y 0} (hx : x ∈ degree B.Y 0 d) :
    InDegree d (correctedClass B x) := by
  have := source_noetherian p B
  let a := (chernData (Cotangent.models p)).cap B
  have h (i : ℕ) {n : ℕ} {y : CH B.Y 8} (hy : y ∈ degree B.Y 8 n) :
      a i y ∈ degree B.Y 8 (n+i) := by
    change cap (Cotangent.models p) projections B i y ∈ _
    rw [← A4.cap_act _ (Cotangent.smooth_dimensions p _)]
    exact act_degree _ _ 8 i hy
  have hb := reduce_mem hx
  have hp := todd_degree a h hb
  change InDegree d (reduce 8 x,0 + Todd.t a (reduce 8 x),
    0 + Todd.t a 0 + Todd.t2 a (reduce 8 x))
  rw [map_zero,zero_add,zero_add,zero_add]
  exact ⟨hb,hp.1,hp.2⟩

theorem corrected_hyper [Smooth B.f] (l : Line B.Y) (j : ℕ) (x : CH B.Y 0) :
    Work.T06.lift (c₁ B 8 l ^ j) (correctedClass B x) =
      correctedClass B ((c₁ B 0 l ^ j) x) := by
  let a := (chernData (Cotangent.models p)).cap B
  have commute (i : ℕ) : Commute (c₁ B 8 l ^ j) (a i) :=
    (cap_line (Cotangent.models p) projections B l i).pow_left j
  have h : Work.T06.lift (c₁ B 8 l ^ j) (constTerm B.Y (reduce 8 x)) =
      constTerm B.Y (reduce 8 ((c₁ B 0 l ^ j) x)) :=
    Prod.ext (reduce_line_power B l 8 j x).symm (Prod.ext (map_zero _) (map_zero _))
  exact (tau_move _ a a (fun i y => DFunLike.congr_fun (commute i).eq y) _).trans
    (congrArg (tau a) h)

#print axioms corrected_degree
#print axioms corrected_hyper
end

variable {F : Type} [Field F] (f : K₀ →+* F)

/-- 選択するのは基本類の七回切断の整数係数の半分だけ。 -/
structure Halves where
  b : CH (bundle f).Y 0
  degree_b : b ∈ degree (bundle f).Y 0 7
  twice : (H₀ f ^ 7) (topPoint f) = (2 : ℤ) • b
  last : (H₀ f ^ 7) b = 0

private theorem construct
    (half : ∀ x, ∃ y, (H₀ f ^ 7) x = (2 : ℤ) • y ∧ (H₀ f ^ 7) y = 0) :
    Nonempty (Halves f) := by
  obtain ⟨t,ht,zt⟩ := half (topPoint f)
  obtain ⟨b,hb,eb,zb⟩ := graded_half f (point_degree f) t ht zt
  exact ⟨⟨b,hb,eb,zb⟩⟩

def finiteHalves : Halves ((Family.inclusion f).comp f) :=
  Classical.choice (construct ((Family.inclusion f).comp f) (split_half f))

def closedHalves [IsAlgClosed F] : Halves f :=
  Classical.choice (construct f (closed_half f))

#print axioms finiteHalves
#print axioms closedHalves

namespace Halves
variable {f} (w : Halves f)

def y : Carrier (bundle f).Y :=
  letI := charZero_stage f
  correctedClass (bundle f) w.b

theorem degree_y : InDegree 7 w.y := by
  have := charZero_stage f
  exact corrected_degree (bundle f) w.degree_b

theorem head : w.y.1 = reduce 8 w.b := rfl

theorem twice_all : Work.T06.lift (h₈ f ^ 7) (beforePush f (unitClass f)) = (2 : ℤ) • w.y := by
  have := charZero_stage f
  have u : beforePush f (unitClass f) = correctedClass (bundle f) (topPoint f) :=
    (point_before f).trans (tau_one _ _).symm
  rw [u,h₈,corrected_hyper]
  change correctedClass (bundle f) ((H₀ f ^ 7) (topPoint f)) = _
  rw [w.twice,map_zsmul]
  rfl

theorem last_all : Work.T06.lift (h₈ f ^ 7) w.y = 0 := by
  have := charZero_stage f
  rw [y,h₈,corrected_hyper]
  change correctedClass (bundle f) ((H₀ f ^ 7) w.b) = _
  rw [w.last,map_zero]
end Halves

abbrev ordinary (w : Halves f) := linearClass f w.b
abbrev value (w : Halves f) := E f w.y

theorem formula (w : Halves f) (i : ℕ) (hi : 2 ≤ i) :
    sectionOp f (5+i) (unitClass f) =
      (2 : ℤ) • value f w i + timesV _ (value f w (i+3)) := by
  unfold value
  rw [E,E,if_pos hi,if_pos (by omega),show 5+i=7+(i-2) by omega,
    show i+3-2 = i-2+3 by omega]
  exact plane_formula f _ _ w.twice_all (i-2)

theorem outside (w : Halves f) (i : ℕ) (hi : 8 < i) :
    ordinary f w i = 0 ∧ value f w i = 0 := by
  refine ⟨linear_zero _ w.last _ hi,?_⟩
  rw [value,E,if_pos (by omega)]
  exact plane_last f _ w.last_all (by omega)

theorem coefficients (w : Halves f) (i : ℕ) (hi : 2 ≤ i) :
    ordinary f w i ∈ degree (model f) 0 i ∧
      InDegree i (value f w i) ∧ (value f w i).1 = reduce 8 (ordinary f w i) ∧
      Q f i (basePoint f) = (2 : ℤ) • ordinary f w i ∧
      sectionOp f (5+i) (unitClass f) = (2 : ℤ) • value f w i + timesV _ (value f w (i+3)) :=
  ⟨linear_degree _ w.degree_b i hi,E_degree _ w.degree_y i hi,
    head_reduced _ w.head i hi,quotient_double _ w.twice i hi,formula f w i hi⟩

abbrev splitClass := ordinary _ (finiteHalves f)
abbrev splitValue := value _ (finiteHalves f)

theorem split_coefficients (i : ℕ) (hi : 2 ≤ i) :
    let g := (Family.inclusion f).comp f
    splitClass f i ∈ degree (splitModel f) 0 i ∧
      InDegree i (splitValue f i) ∧ (splitValue f i).1 = reduce 8 (splitClass f i) ∧
      splitQ f i (basePoint g) = (2 : ℤ) • splitClass f i ∧
      splitOp f (5+i) (unitClass g) = (2 : ℤ) • splitValue f i + timesV _ (splitValue f (i+3)) :=
  coefficients _ (finiteHalves f) i hi

theorem closed_coefficients [IsAlgClosed F] (i : ℕ) (hi : 2 ≤ i) :
    let e := ordinary f (closedHalves f)
    let z := value f (closedHalves f)
    e i ∈ degree (model f) 0 i ∧ InDegree i (z i) ∧ (z i).1 = reduce 8 (e i) ∧
      Q f i (basePoint f) = (2 : ℤ) • e i ∧
      sectionOp f (5+i) (unitClass f) = (2 : ℤ) • z i + timesV _ (z (i+3)) :=
  coefficients _ (closedHalves f) i hi

#print axioms split_coefficients
#print axioms closed_coefficients

end H4.Stacks433.Two.Ground.Split
end
