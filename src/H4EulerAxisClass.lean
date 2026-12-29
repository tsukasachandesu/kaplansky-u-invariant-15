import H4EulerAxisLift
import H4EulerLocalIndependent
import H4EulerGroundDegrees
/-!
# 商束の第八類と指定した等方直線の入射類

分裂枠の方向ごとに Q₈[X] は被約入射サイクルの 2 倍である。
局所環の計算と順像は整数係数で行う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.AxisCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.Work.T17 H4.Orthogonal H4.Orthogonal.BigCell
open H4.Stacks433.Two.Ground.Split H4.Stacks433.Homogeneous
open PointCut H4.Stacks433.EulerGeometry.LocalCut
attribute [local instance] noethStage stageIntegral rootsChar
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}
variable (e : Adapted f)
open H4.LM.BaseChange
variable {K : Type} [Field K]
open H4.Work.T06
local instance : AlgebraicGeometry.IsNoetherian (bundle f).Y := source_noetherian _ (bundle f)

theorem regular : RegularCuts (s:=sectionAt e) (zeroSet e) mult cuts := by
  refine ⟨fun _ => Iff.rfl,fun x hx => ⟨?_,coord e x,?_⟩⟩
  · exact Hironaka.isRegularLocalRing_stalk_of_smooth (Split.scalar f) x
  apply independent_chain (K:=(bundle f).Y.residueField x) _ _ _ _ simple
    (fun _ h => List.mem_append_left _ h) (by decide) (by decide)
  · intro i hi
    have ne := ((mem_simple i).mp hi).2.2
    rw [sectionAt,atIndex,if_neg ne,mult,if_neg ne,pow_one]
  · intro i hi ha I hI
    have eq : i = 12 := List.mem_singleton.mp ((List.mem_append.mp hi).resolve_left ha)
    subst i
    exact double_cut e _ _ (ray_iso x) (coord_unit e x hx) I hI
  intro i hi
  obtain ⟨g,loc,n,m,z⟩ := separation e hx i hi
  exact ⟨g,loc,bot_le,n,m,z⟩

theorem thirteenth (m : ℤ) :
    letI := charZero_stage f
    (c₁ (bundle f) m (hyperplane f) ^ 13) (prime m (genericPoint (bundle f).Y)) =
      (2 : ℤ) • cl m (components (zeroSet e)) := by
  have := charZero_stage f
  have h := (regular e).formula (bundle f).qp (fun _ => hyperplane f) (sections e)
    (closed e) positive m
  rw [product,Nat.cast_ofNat,H4.Stacks433.Euler.word,List.map_const',List.prod_replicate] at h
  exact h

theorem project_class :
    sendAt 0 (bundle f) (cl 0 (components (zeroSet e))) = incidence f (direction e) := by
  have := charZero_stage f
  apply proper_components (bundle f).f (closed e) (closed_member _ _ _) (bijection e)
    (degree_one e) _ _ (push_dim _ (Fiber.relative_dim _ _ (atlas f)))
  intro x hx
  exact (regular e).height (fun _ => hyperplane f) (sections e) positive
    (Low.graded_of_finiteType (Split.scalar f)) hx

theorem eighth :
    Q f 8 (basePoint f) = (2 : ℤ) • incidence f (direction e) := by
  have := charZero_stage f
  rw [quotient_moments,A4.moments,A3.hyper_eq]
  change sendAt 0 (bundle f) ((c₁ (bundle f) 0 (hyperplane f) ^ 13)
    (flatPull (bundle f).f 0 (prime 0 (genericPoint (model f))))) = _
  rw [flatPull_top,thirteenth e,map_zsmul,project_class]

theorem closed_eighth_class (f : K₀ →+* F) [IsAlgClosed F] (v : V → F) (hv : v ≠ 0)
    (iso : Diag (coeff f) v = 0) :
    Q f 8 (basePoint f) = (2 : ℤ) • incidence f v := by
  obtain ⟨e,rfl⟩ := closed_frame f v hv iso
  exact eighth e

theorem split_eighth_class (f : K₀ →+* F) :
    let g := (Family.inclusion f).comp f
    ∀ v : V → fieldOfRoots f, v ≠ 0 → Diag (coeff g) v = 0 →
      Q g 8 (basePoint g) = (2 : ℤ) • incidence g v := by
  intro g v hv iso
  have := charZero_stage g
  obtain ⟨a⟩ := Family.split_frame f
  have a' : Adapted g := a
  obtain ⟨e,rfl⟩ := a'.aim (diagonal_nondegenerate _ (coeff_ne g)) v hv iso
  exact eighth e

#print axioms regular
#print axioms thirteenth
#print axioms project_class
#print axioms closed_eighth_class
#print axioms split_eighth_class

end H4.Stacks433.Two.Ground.AxisCut
end
