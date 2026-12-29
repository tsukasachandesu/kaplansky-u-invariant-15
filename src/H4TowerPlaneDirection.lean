import H4TowerPlaneStalk
import H4EulerCenter

/-! # 閉部分を切り出す方程式の微分と接方向の像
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
open Hironaka KaehlerDifferential H4.LM.Bertini Cotangent
variable {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {i : Y ⟶ X} [IsClosedImmersion i] {ι : Type}
    {s : ι → Values X}
local infixr:80 " ≫ₚ " => CategoryStruct.comp
variable {A : Projectivization p p (𝟙 X)} {B : Projectivization q q (𝟙 Y)}
    {r : B.space.Y ⟶ A.space.Y}

section
variable {T : Scheme.{0}} {g : T ⟶ Y} {f : T ⟶ A.space.Y}
    (e : f ≫ₚ A.space.f = g ≫ₚ i)
include e in
theorem probe_stalk (s : T) (O : X.Opens) (a : Γ(X,O))
    (hx : A.space.f (f s) ∈ O) (hy : i (g s) ∈ O) :
    (f.stalkMap s).hom (((A.space.f ≫ₚ 𝟙 X).stalkMap (f s)).hom
      (X.presheaf.germ O _ hx a)) =
    (g.stalkMap s).hom (Y.presheaf.germ (i ⁻¹ᵁ O) _ hy (i.app O a)) := by
  rw [Scheme.Hom.stalkMap_comp,Scheme.Hom.stalkMap_id]
  change (A.space.f.stalkMap (f s) ≫ₚ f.stalkMap s).hom
      (X.presheaf.germ O ((f ≫ₚ A.space.f) s) hx a) = _
  rw [← Scheme.Hom.stalkMap_comp]
  have aux (u : T ⟶ X) (hu : u = g ≫ₚ i) (m : u s ∈ O) :
      (u.stalkMap s).hom (X.presheaf.germ O _ m a) =
      (g.stalkMap s).hom (Y.presheaf.germ (i ⁻¹ᵁ O) _ hy (i.app O a)) := by
    subst u
    rw [Scheme.Hom.stalkMap_comp,← i.germ_stalkMap_apply]
    rfl
  exact aux _ e hx


include e in
theorem horizontal (base : i ≫ₚ p = q) (hs : Equations i s) (t : T)
    (van : ∀ a, (f.stalkMap t).hom (speed A (s a) (f t)) = 0) :
    A5.Conormal.Horizontal A q i f g t := by
  have ey : A.space.f (f t) = i (g t) := congrArg (fun b : T ⟶ X => b t) e
  obtain ⟨w,hw,exp⟩ := across (C:=LocalRing (f t)) (K:=LocalRing t)
    (α:=((A.space.f ≫ₚ 𝟙 X).stalkMap (f t)).hom)
    base hs (A.quotient.d (f t)) (f.stalkMap t).hom (g.stalkMap t).hom ey
    (probe_stalk e t) van
  exact ⟨w,exp,hw⟩

end

open A5.Conormal IsLocalRing
variable [IsIntegral X] [IsIntegral Y] [Smooth p] [Smooth q]

/-- 微分が同時に非単元になる全ての点は切断の接方向に属する。 -/
theorem outside (base : i ≫ₚ p = q) (hs : Equations i s)
    (pr : r ≫ₚ A.space.f = B.space.f ≫ₚ i) (ind : ClosedLift.Induced i A B r)
    {u : Z ⟶ A.space.Y} [Mono u] {π : Z ⟶ Y} (e : u ≫ₚ A.space.f = π ≫ₚ i)
    (j : B.space.Y ⟶ Z) (hj : j ≫ₚ u = r)
    (t : Z) (ht : t ∉ Set.range j) :
    ∃ a, IsUnit (EulerGeometry.read u (speed A (s a)) t) := by
  let P := fun (z : Z) (I : Ideal (LocalRing z)) =>
    (∀ a, EulerGeometry.read u (speed A (s a)) z ∈ I) → z ∈ Set.range j
  suffices ∀ (R : CommRingCat.{0}) [IsLocalRing R] (f : Spec R ⟶ Z),
      P (f (center R)) (RingHom.ker (f.stalkMap (center R)).hom) by
    by_contra! bad
    exact ht (local_test P this t (maximalIdeal _) (maximalIdeal.isMaximal _).ne_top
      fun a => (mem_maximalIdeal _).mpr (bad a))
  intro R inst f van
  have eq : (f ≫ₚ u) ≫ₚ A.space.f = (f ≫ₚ π) ≫ₚ i := by rw [Category.assoc,e,Category.assoc]
  have zero (a : ι) :
      ((f ≫ₚ u).stalkMap (center R)).hom (speed A (s a) ((f ≫ₚ u) (center R))) = 0 := by
    rw [Scheme.Hom.stalkMap_comp]
    exact RingHom.mem_ker.mp (van a)
  obtain ⟨w,hw⟩ := A5.Conormal.lift pr ind (s:=center R) (fun z => specializes_closedPoint z)
    eq (horizontal eq base hs _ zero)
  have back : w ≫ₚ j = f := by
    apply (cancel_mono u).mp
    rw [Category.assoc,hj,hw]
  exact ⟨w (center R),congrArg (fun b : Spec R ⟶ Z => b (center R)) back⟩

#print axioms horizontal
#print axioms outside
end H4.Stacks433.Plane
end
