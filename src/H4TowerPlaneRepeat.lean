import H4TowerPlaneHalve
import H4Work10CoordinatesInitial

/-! # 同じ補正を保つ一般平面入射を任意の列について反復する
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open Kap15 H4.Generic.IncidenceChart H4.Work.T10 H4.Work.T10.Family
open H4.LM.BaseChange H4.Stacks433.A3 H4.Stacks433.Two.Ground
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.EightNine
open H4.Stacks433.TowerNine H4.Tower.Newton
open scoped IsMulCommutative
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1100000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F)
open H4.Work.T09 H4.Work.T17
attribute [local instance] IndexDegree.model_proper

def weight : List ℕ → ℤ
  | [] => 0
  | n :: l => weight l + ↑(2+n:ℕ)

/-- The entries of the list count hyperplanes in addition to the moving plane.
The corresponding Chern index is two more than the entry. -/
def steps (x y : CH (model f) 0) : List ℕ → CH (model f) 0 × CH (model f) 0
  | [] => (x,y)
  | n :: l =>
    let u := steps x y l
    (Q f (2+n) u.1, Q f (2+n) u.2 + derivative f (2+n) u.1)

def Scaled (d : ℤ) (r : ℕ) (x y : CH (model f) 0) : Prop :=
  ∃ (K : Type) (_ : Field K) (j : F →+* K),
    Nonempty (Pairs (Kap15.coeff (j.comp f)) 0 7) ∧
    ∃ u v : CH (model (j.comp f)) 0,
      (letI := charZero_stage (j.comp f); Realized (proj (j.comp f)) d u v) ∧
      baseRes f j 0 x = (2:ℤ)^r • u ∧ baseRes f j 0 y = (2:ℤ)^r • v

theorem advance {d : ℤ} {r : ℕ} {x y : CH (model f) 0}
    (h : Scaled f d r x y) (n : ℕ) :
    Scaled f (d + ↑(2+n:ℕ)) (r+1) (Q f (2+n) x)
      (Q f (2+n) y + derivative f (2+n) x) := by
  obtain ⟨K,k,j,⟨s⟩,u,v,hu,ex,ey⟩ := h
  let b := Axes.inclusion K
  let g := j.comp f
  have := charZero_stage g
  have := charZero_stage (b.comp g)
  obtain ⟨a,c,good,ha,hc⟩ := halve g s n hu
  refine ⟨_,_,b.comp j,⟨s.map b⟩,a,c,good,?_,?_⟩
  · rw [← baseRes_comp,base_quotient,ex,map_zsmul,map_zsmul,ha,pow_succ,mul_smul]
  · rw [← baseRes_comp,map_add,base_quotient,derivative_over,ex,ey,map_zsmul,map_zsmul,
      ← zsmul_add,map_zsmul,hc,pow_succ,mul_smul]

theorem extract {d : ℤ} {x y : CH (model f) 0}
    (h : letI := charZero_stage f; Realized (proj f) d x y) (l : List ℕ) :
    Scaled f (d + weight l) l.length (steps f x y l).1 (steps f x y l).2 := by
  induction l with
  | nil =>
    simp only [weight,add_zero,steps,List.length_nil]
    let j := Family.inclusion f
    exact ⟨_,_,j,⟨rootPairs f⟩,_,_,finite_start f h,
      by rw [pow_zero,one_zsmul],by rw [pow_zero,one_zsmul]⟩
  | cons n l ih =>
    rw [weight,← add_assoc,List.length_cons,steps]
    exact advance f ih n

#print axioms advance
#print axioms extract
end H4.Stacks433.Plane
end
