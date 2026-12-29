import H4TowerPlaneSpecialize
import H4TowerPlaneGeneric

/-! # 一般パラメータで滑らかで正しい次元の平面切断を作る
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
open H4.LM.Bertini H4.Work.Moving
local infixr:80 " ≫ₑ₉ " => CategoryStruct.comp
namespace Axes

abbrev parameter (k : Type) [Field k] := family (Spec (.of k))
abbrev Extension (k : Type) [Field k] : Type := (parameter k).functionField
def inclusion (k : Type) [Field k] : k →+* Extension k :=
  (Spec.preimage (eta (parameter k) ≫ₑ₉ π (Spec (.of k)))).hom
theorem eta_map (k : Type) [Field k] :
    eta (parameter k) ≫ₑ₉ π (Spec (.of k)) = Spec.map (CommRingCat.ofHom (inclusion k)) :=
  (Spec.map_preimage _).symm

theorem char (k : Type) [Field k] [CharZero k] : CharZero (Extension k) := by
  letI := (inclusion k).toAlgebra
  exact charZero_of_injective_algebraMap (inclusion k).injective

variable {p : X ⟶ Spec (.of k)} [Smooth p] [IsIntegral X]
    {d : Z ⟶ X} {q : Z ⟶ Spec (.of (Extension k))}
    (sq : IsPullback d q p (Spec.map (CommRingCat.ofHom (inclusion k))))

include sq in
theorem base_integral [Nonempty Z] : IsIntegral Z :=
  generic_integral (parameter_square p (eta (parameter k)) sq (eta_map k))

include sq in
theorem base_dimension [IsIntegral Z] :
    (Order.height (genericPoint Z)).toNat = (Order.height (genericPoint X)).toNat := by
  have h := affine_smooth Param p
  have c : Smooth (AffineSpace.map Param p ≫ₑ₉ π (Spec (.of k))) := by
    rw [AffineSpace.map_over]
    infer_instance
  have e := generic_dim (parameter_square p (eta (parameter k)) sq (eta_map k))
  rw [(free_rank Param X).dimension p] at e
  exact (Nat.add_right_cancel e).symm

variable {L : Line X} (A : Axes L)

def chosen (d : Z ⟶ X) (q : Z ⟶ Spec (.of (Extension k))) : Axes (L.pull d) :=
  (A.pull d).turn (constants q (eta (parameter k)))

include sq in
/-- The moving maximal plane cuts any smooth integral scheme carrying
these coordinates in a smooth integral scheme of codimension seven, or misses it. -/
theorem generic_plane [IsIntegral Z] :
    ∃ (W : Scheme.{0}) (j : W ⟶ Z), IsClosedImmersion j ∧
      Spread.IsZeroScheme j (A.chosen d q).eqs ∧
      (Nonempty W → ∃ _ : IsIntegral W, Smooth (j ≫ₑ₉ q) ∧
        (Order.height (genericPoint Z)).toNat = (Order.height (genericPoint W)).toNat + 7) := by
  obtain ⟨Y,g,hg,cut⟩ := A.universal.zero_scheme (π X ≫ₑ₉ p)
  obtain ⟨W,j,b,hj,left,z⟩ := A.specialize cut p sq (eta (parameter k)) (eta_map k)
  refine ⟨W,j,hj,z,?_⟩
  intro hn
  have : Nonempty Y := hn.map b
  have hI := A.integral cut p
  have hs := A.smooth_projection cut p
  have h : Smooth ((g ≫ₑ₉ AffineSpace.map Param p) ≫ₑ₉ π (Spec (.of k))) := by
    rw [Category.assoc,AffineSpace.map_over,← Category.assoc]
    infer_instance
  rw [base_dimension sq]
  exact generic_cut (X:=X) left Shift.total_card (A.total_dimension cut p)
end Axes

#print axioms Axes.base_integral
#print axioms Axes.base_dimension
#print axioms Axes.generic_plane
end H4.Stacks433.Plane
end
