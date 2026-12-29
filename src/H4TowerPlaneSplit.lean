import H4TowerPlaneAxes
import H4EulerIndexLines
import H4EulerPolarFrame
import H4A3LocalFrames

/-! # 七双曲対から入射切断に用いる座標を作る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.Work.T04 H4.Work.T05 H4.Work.T06 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
open H4.Stacks433.Two.Ground.Split H4.Stacks433.Two.Ground.Rational
open H4.Work.T04.Hyperplane H4.Stacks433.A3
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
attribute [local instance] noethStage stageIntegral rootsChar

/-- 一般点での二次関係を各点の局所環に戻す。両項の枠の変換係数は同じ二乗。 -/
private theorem quadratic_germ {X : Scheme.{0}} [IsIntegral X] {L : Cycles.Frames X}
    (w : L.Section) (x v : Ix → L.Section)
    (h : dot x v (genericPoint X) + val w (genericPoint X) ^ 2 = 0) (t : X) :
    (∑ j, (x j).eqn t * (v j).eqn t) + w.eqn t ^ 2 = 0 := by
  let z := genericPoint X
  let a (y : X) := (∑ j, (x j).eqn y * (v j).eqn y) + w.eqn y ^ 2
  have eb : a z = 0 := by
    by_contra ne
    have u : IsUnit (a z : X.functionField) := isUnit_iff_ne_zero.mpr ne
    apply (IsLocalRing.residue_ne_zero_iff_isUnit (a z)).mpr u
    simp only [a,map_add,map_pow,map_sum,map_mul]
    exact h
  have σ : z ⤳ t := genericPoint_specializes t
  have e (s : L.Section) : germ σ (s.eqn t) = L.ratioGerm σ * s.eqn z := s.at_generic σ
  have zero : germ σ (a t) = 0 := by
    calc
      _ = L.ratioGerm σ ^ 2 * a z := by
        simp only [a,map_add,map_sum,map_mul,map_pow,e]
        rw [mul_add,Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring
      _ = 0 := by rw [eb,mul_zero]
  obtain ⟨V,ht,b,hb⟩ := X.presheaf.exists_germ_eq (a t)
  rw [← hb,germ_of_section] at zero
  have zb : b = 0 := (map_eq_zero_iff _ (germ_injective_of_isIntegral X _ _)).mp zero
  change a t = 0
  rw [← hb,zb,map_zero]

variable {F : Type} [Field F] (f : K₀ →+* F)

private theorem regular_axis (u : Lin F) : (hyperplane f).IsSection (linearAxis f u).eqn := by
  have e : hyperplane f = (Work.T04.asLine plane.O1).pull (project f) := by
    change ((Work.T04.asLine plane.O1).pull plane.edge).pull (top f) = _
    rw [Split.project,Line.pull_comp]
  have h (i : V) : (hyperplane f).IsSection (axis f i).eqn := by
    rw [e,show (axis f i).eqn = fun t =>
      ((project f).stalkMap t).hom ((sectionAtGround i).eqn (project f t)) from
      funext ((sectionAtGround i).pull_eqn (project f))]
    exact section_read (section_line (sectionAtGround i)) (project f)
  let b := fun i => Segre.read (Split.scalar f) (u (vec F i))
  rw [show (linearAxis f u).eqn = fun t => ∑ i, globalValue (b i) t * (axis f i).eqn t from
    funext (weighted_eqn b (axis f))]
  apply Polar.sum_sections (a:=fun i t => globalValue (b i) t * (axis f i).eqn t)
  intro i t
  have c : GermAt t (globalValue (b i)) := ⟨⊤,trivial,b i,fun _ _ => rfl⟩
  simpa only [mul_assoc] using c.mul (h i t)

variable (p : Pairs (coeff f) 0 7)

def splitAxes : Axes (hyperplane f) where
  w := (linearAxis f (p.z 0)).eqn
  x j := (adjusted f p j).eqn
  v j := (linearAxis f (p.v j)).eqn
  hw := regular_axis f _
  hx _ := regular_axis f _
  hv _ := regular_axis f _
  quad t := by
    have := (bundle f).integral
    exact quadratic_germ (linearAxis f (p.z 0)) (adjusted f p) (linearAxis f ∘ p.v)
      (ray_equation f p _ fun j => Fin.elim0 j) t
  nz t hv := by
    by_contra! hu
    have hu' : AllZero (adjusted f p) t :=
      fun j => not_ne_iff.mp (fun n => hu j ((nz _ _).mp n))
    have hv' : AllZero (linearAxis f ∘ p.v) t :=
      fun j => not_ne_iff.mp (fun n => hv j ((nz _ _).mp n))
    have e := ray_equation f p t (fun j => Fin.elim0 j)
    have de : dot (adjusted f p) (linearAxis f ∘ p.v) t = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hu' j,zero_mul])
    rw [de,zero_add] at e
    exact (pow_ne_zero 2 (ray_nonzero f p t (fun j => Fin.elim0 j) hu' hv')) e

include p in
theorem split_axes : Nonempty (Axes (hyperplane f)) := ⟨splitAxes f p⟩

#check split_axes
#print axioms splitAxes
#print axioms split_axes
end H4.Stacks433.Plane
end
