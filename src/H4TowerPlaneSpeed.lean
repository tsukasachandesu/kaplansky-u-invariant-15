import H4TowerPlaneStalk
import H4EulerPolarFrame

/-! # 零切断上での微分は二つの直線束のテンソル積の切断になる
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
open Hironaka Bertini
variable {p : X ⟶ Spec (.of k)} (A : Projectivization p p (𝟙 X))
    {Z : Scheme.{0}} (u : Z ⟶ A.space.Y)
local notation "ρ" => CategoryStruct.comp u A.space.f
def slope (z : Z) (a : LocalRing (ρ z)) : LocalRing z :=
  (u.stalkMap z).hom (onStalk p (C:=LocalRing (u z))
    (α:=((CategoryStruct.comp A.space.f (𝟙 X)).stalkMap (u z)).hom)
    (A.quotient.d (u z)) a)

theorem slope_rule (z : Z) :
    Spread.Rule ((ρ).stalkMap z).hom (slope A u z) := by
  let y := (CategoryStruct.comp A.space.f (𝟙 X)) (u z)
  let _ := stalkAlgebra k p y
  let β : LocalRing y →+* LocalRing (u z) :=
    ((CategoryStruct.comp A.space.f (𝟙 X)).stalkMap (u z)).hom
  let _ := β.toAlgebra
  let v : Module.Dual (LocalRing (u z)) (Forms k (LocalRing y) (LocalRing (u z))) :=
    A.quotient.d (u z)
  have eq (a) : (u.stalkMap z).hom (β a) = ((ρ).stalkMap z).hom a := by
    unfold β
    rw [Scheme.Hom.stalkMap_comp,Scheme.Hom.stalkMap_id,Scheme.Hom.stalkMap_comp]
    rfl
  have h : Spread.Rule β (Spread.read k v) := Spread.read_rule k v
  change Spread.Rule _ (fun a => (u.stalkMap z).hom (Spread.read k v a))
  constructor
  · intro x y
    rw [h.add,map_add]
  · intro x y
    rw [h.mul,map_add,map_mul,map_mul,eq,eq]
    rfl

theorem speed_regular {L : Line X} {s : Values X} (hs : L.IsSection s)
    (zero : ∀ z, EulerGeometry.read ρ s z = 0) :
    ((A.hyperplane.pull u).tensor (L.pull ρ)).IsSection (EulerGeometry.read u (speed A s)) := by
  intro t
  obtain ⟨U,hU,a,ha⟩ := hs (ρ t)
  obtain ⟨V,hV,m,b,hb⟩ := A.quotient.localForm U a (u t) hU
  refine ⟨u ⁻¹ᵁ V,hV,u.app V b,?_⟩
  intro z hz
  have hv : u z ∈ V := hz
  have h : ρ z ∈ U := m hv
  let α := (u.stalkMap z).hom
  let β := ((ρ).stalkMap z).hom
  let k₁ := ((A.hyperplane.frame (u t) (u z))⁻¹).val
  let k₂ := ((L.frame (ρ t) (ρ z))⁻¹).val
  rw [← u.germ_stalkMap_apply,hb (u z) hv,map_mul]
  change slope A u z (X.presheaf.germ U (ρ z) h a) * α k₁ =
    slope A u z (s (ρ z)) * ((((A.hyperplane.pull u).tensor (L.pull ρ)).frame t z)⁻¹).val
  have sf : ((A.hyperplane.pull u).tensor (L.pull ρ)).frame t z =
      Units.map α.toMonoidHom (A.hyperplane.frame (u t) (u z)) *
      Units.map β.toMonoidHom (L.frame (ρ t) (ρ z)) := rfl
  have he := ha (ρ z) h
  change X.presheaf.germ U (ρ z) h a = s (ρ z) * k₂ at he
  have hz' : β (s (ρ z)) = 0 := zero z
  rw [he,(slope_rule A u z).mul,sf,mul_inv,← map_inv,← map_inv]
  change (β (s (ρ z)) * _ + β k₂ * _) * α k₁ = _ * (α k₁ * β k₂)
  rw [hz',zero_mul,zero_add]
  ring

/-- 微分した内積のうち、切断の値を含む全項が消える。 -/
theorem speed_orthogonal {n : ℕ} {x s : Family X n}
    (rel : Polar.form x s = 0)
    (zero : ∀ i z, EulerGeometry.read ρ (s i) z = 0) :
    Polar.form (Homogeneous.read ρ x) (fun i => EulerGeometry.read u (speed A (s i))) = 0 := by
  funext z
  let v := slope A u z
  have rule : Spread.Rule ((ρ).stalkMap z).hom v := slope_rule A u z
  have v0 : v 0 = 0 := by simpa using rule.mul 0 0
  let d : LocalRing (ρ z) →+ LocalRing z := ⟨⟨v,v0⟩,rule.add⟩
  have e : ∑ i, x i (ρ z) * s i (ρ z) = 0 := congrFun rel (ρ z)
  have k := congrArg d e
  rw [map_sum,map_zero] at k
  refine Eq.trans (Finset.sum_congr rfl ?_) k
  intro i _
  change ((ρ).stalkMap z).hom (x i (ρ z)) * v (s i (ρ z)) = v _
  have eq : ((ρ).stalkMap z).hom (s i (ρ z)) = 0 := zero i z
  rw [rule.mul,eq,zero_mul,add_zero]

#print axioms speed_orthogonal
#print axioms slope_rule
#print axioms speed_regular
end H4.Stacks433.Plane
end
