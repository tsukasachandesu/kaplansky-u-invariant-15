import H4EulerSpreadVector
import H4D5Frames

/-! # 任意の射で余接方向を引き戻す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Work.T06 Hironaka

open H4.Stacks433.Cotangent
variable {Z : Scheme.{0}} {p : X ⟶ Spec (.of k)} {s : T ⟶ X}
    {g : Y ⟶ X} {L : Line T}

theorem pull_vector (u : Y ⟶ T) (y : Y) (D : vector p s (u y)) :
    ∃ e : vector p (u ≫ₘ s) y, ∀ x : LocalRing (s (u y)),
      value e x = u.stalkMap y (value D x) := by
  let _ := stalkAlgebra k p (s (u y))
  let _ := (s.stalkMap (u y)).hom.toAlgebra
  let _ : Algebra (LocalRing (s (u y))) (LocalRing y) := ((u ≫ₘ s).stalkMap y).hom.toAlgebra
  let δ := fun x : LocalRing (s (u y)) => u.stalkMap y (value D x)
  have h := read_rule k (R:=LocalRing (s (u y))) (C:=LocalRing (u y)) D
  have rule : Rule ((u ≫ₘ s).stalkMap y).hom δ := by
    constructor
    · intro a b
      unfold δ value
      rw [h.add,map_add]
    intro a b
    unfold δ value
    rw [h.mul,map_add,map_mul,map_mul]
    simp only [Scheme.Hom.stalkMap_comp]
    rfl
  have hz (x : k) : δ (algebraMap k (LocalRing (s (u y))) x) = 0 := by
    unfold δ value
    rw [read_const,map_zero]
  obtain ⟨e,he⟩ := rule_read k (R:=LocalRing (s (u y))) (C:=LocalRing y) δ rule hz
  exact ⟨e,fun x => congrFun he x⟩

theorem pull_direction (v : Direction p s L) (u : Y ⟶ T) (e : u ≫ₘ s = g) :
    ∃ w : Direction p g (L.pull u),
      (∀ y, w.scalar y = u.stalkMap y (v.scalar (u y))) ∧
      ∀ (O : X.Opens) (a : Γ(X,O)) (y : Y) (hy : g y ∈ O) (hu : s (u y) ∈ O),
        evaluate p g w.d O a y hy = u.stalkMap y (evaluate p s v.d O a (u y) hu) := by
  subst g
  choose d hd using fun y => pull_vector u y (v.d (u y))
  let h := fun y => u.stalkMap y (v.scalar (u y))
  have eq (O : X.Opens) (a : Γ(X,O)) (y : Y) (hy : (u ≫ₘ s) y ∈ O) :
      evaluate p (u ≫ₘ s) d O a y hy = u.stalkMap y (evaluate p s v.d O a (u y) hy) :=
    hd y _
  refine ⟨⟨h,?_,d,?_,?_⟩,fun _ => rfl,fun O a y hy _ => eq O a y hy⟩
  · intro y
    have z := GermAt.pull u (x:=y) (v.regular (u y))
    simp only [map_mul] at z
    exact z
  · intro O a y hy
    obtain ⟨W,hW,i,b,hb⟩ := v.localForm O a (u y) hy
    refine ⟨u ⁻¹ᵁ W,hW,fun z hz => i hz,u.app W b,fun z hz => ?_⟩
    rw [← u.germ_stalkMap_apply W z hz b,hb,map_mul,eq]
    rfl
  intro y
  rcases v.onto (u y) with a|⟨O,b,hb,hu⟩
  · exact .inl (a.map (u.stalkMap y).hom)
  refine .inr ⟨O,b,hb,?_⟩
  rw [eq]
  exact hu.map (u.stalkMap y).hom

#print axioms pull_direction

end H4.Stacks433.EulerGeometry.Spread
end
