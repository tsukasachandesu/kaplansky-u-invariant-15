import H4TowerPlaneSmooth
import H4LowDegrees

/-! # 普遍入射の整性と次元を同じチャートで得る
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
open H4.LM.Bertini
local infixr:80 " ≫ᵢₚ " => CategoryStruct.comp
namespace Axes
open Shift
variable {L : Line X} (A : Axes L) {g : Y ⟶ family X} [IsClosedImmersion g]
    (cut : Spread.IsZeroScheme g A.universal.eqs)

variable [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]

include cut p in
/-- A single nonempty affine chart is dense, since the projection to X is open. -/
theorem integral [Nonempty Y] : IsIntegral Y := by
  let f := g ≫ᵢₚ π X
  have sm : Smooth f := A.smooth_projection cut p
  have red := Hironaka.isReduced_of_smooth (f ≫ᵢₚ p)
  obtain ⟨t⟩ := ‹Nonempty Y›
  obtain ⟨i,U,ht,h,sq⟩ := A.charts cut t
  have : Nonempty U := ⟨⟨_,ht⟩⟩
  have den : Dense (Set.range h) :=
    ((U.isOpen.dense ⟨_,ht⟩).preimage f.isOpenMap).mono fun _ z => on_chart sq z
  have irr := ((IrreducibleSpace.isIrreducible_univ (AffineSpace (Free i) U.toScheme)).image
    h h.continuous.continuousOn).closure
  rw [Set.image_univ,den.closure_eq] at irr
  have : IrreducibleSpace Y := { toNonempty := ⟨t⟩, isPreirreducible_univ := irr.2 }
  exact isIntegral_of_irreducibleSpace_of_isReduced _

include cut p in
theorem total_dimension [IsIntegral Y] :
    (Order.height (genericPoint Y)).toNat = (Order.height (genericPoint X)).toNat + 49 := by
  obtain ⟨i,U,ht,h,sq⟩ := A.charts cut (genericPoint Y)
  have : Nonempty U := ⟨⟨_,ht⟩⟩
  have : IsOpenImmersion h := MorphismProperty.of_isPullback (P:=@IsOpenImmersion) sq.flip inferInstance
  have sm := A.smooth_projection cut p
  have hf := Low.height_open ((g ≫ᵢₚ π X) ≫ᵢₚ p) h (genericPoint _)
  have hu := Low.height_open p U.ι (genericPoint _)
  rw [genericPoint_eq_of_isOpenImmersion] at hf hu
  have ha := affine_smooth (Free i) (U.ι ≫ᵢₚ p)
  rw [hf,hu,(free_rank (Free i) U.toScheme).dimension (U.ι ≫ᵢₚ p),free_card]

end Axes

#print axioms Axes.integral
#print axioms Axes.total_dimension
end H4.Stacks433.Plane
end
