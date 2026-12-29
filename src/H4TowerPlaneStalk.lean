import H4TowerPlaneDerivation
import H4A5Factor

/-! # 余次元を固定せず閉埋め込みの茎に方向を降ろす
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
def Equations (i : Y ⟶ X) (s : ι → Values X) : Prop :=
  ∀ y, RingHom.ker (i.stalkMap y).hom = Ideal.span (Set.range fun j => s j (i y))

theorem Equations.zero (h : Equations i s) (y : Y) (j : ι) :
    (i.stalkMap y).hom (s j (i y)) = 0 := by
  rw [← RingHom.mem_ker,h y]
  exact Ideal.subset_span ⟨j,rfl⟩

abbrev DerivAt (p : X ⟶ Spec (.of k)) {C : CommRingCat.{0}} (x : X)
    (α : LocalRing x →+* C) :=
  letI := stalkAlgebra k p x
  letI := α.toAlgebra
  Module.Dual C (Forms k (LocalRing x) C)

def onStalk (p : X ⟶ Spec (.of k)) {C : CommRingCat.{0}} {x : X}
    {α : LocalRing x →+* C} (v : DerivAt p x α) (u : LocalRing x) : C :=
  letI := stalkAlgebra k p x
  letI := α.toAlgebra
  v (df k C u)

/-- 法直線の A5.Conormal.descend_at を有限個の方程式へ拡張する。 -/
theorem across {C K : CommRingCat.{0}} (base : CategoryStruct.comp i p = q)
    (hs : Equations i s) {x : X} {y : Y} {α : LocalRing x →+* C}
    (v : DerivAt p x α) (φ : C →+* K) (θ : LocalRing y →+* K)
    (e : x = i y)
    (sq : ∀ (O : X.Opens) (a : Γ(X,O)) (hx : x ∈ O) (hy : i y ∈ O),
      φ (α (X.presheaf.germ O x hx a)) =
        θ (Y.presheaf.germ (i ⁻¹ᵁ O) y hy (i.app O a)))
    (van : ∀ j, φ (onStalk p (α:=α) v (s j x)) = 0) :
    ∃ w : LocalRing y → K,
      (∀ (O : X.Opens) (b : Γ(X,O)) (h : x ∈ O) (hy : i y ∈ O),
        φ (onStalk p (α:=α) v (X.presheaf.germ O x h b)) =
          w (Y.presheaf.germ (i ⁻¹ᵁ O) y hy (i.app O b))) ∧
      (letI := stalkAlgebra k q y
       ∀ {m : ℕ} (a : LocalRing y) (b d : Fin m → LocalRing y),
         D k _ a = ∑ j, d j • D k _ (b j) → w a = ∑ j, θ (d j) * w (b j)) := by
  subst x
  let _ := stalkAlgebra k p (i y)
  let _ := stalkAlgebra k q y
  let _ := (i.stalkMap y).hom.toAlgebra
  let _ := α.toAlgebra
  have tower : IsScalarTower k (LocalRing (i y)) (LocalRing y) := by
    have e := stalk_comp i p y
    rw [base] at e
    exact IsScalarTower.of_algebraMap_eq' e.symm
  have square (r) : φ (α r) = θ ((i.stalkMap y).hom r) := by
    obtain ⟨O,h,a,rfl⟩ := X.presheaf.exists_germ_eq r
    rw [sq _ _ h h,i.germ_stalkMap_apply]
  obtain ⟨w,hw,exp⟩ := descend_forms (k:=k) (R:=LocalRing (i y)) (S:=LocalRing y)
    (C:=C) (K:=K) (i.stalkMap_surjective y) _ (hs y).symm v φ θ square
      (by rintro _ ⟨j,rfl⟩; exact van j)
  refine ⟨w,?_,exp⟩
  intro O b h hy
  exact (hw _).trans (congrArg w (i.germ_stalkMap_apply O y hy b))

def speed (A : Projectivization p p (𝟙 X)) (b : Values X) : Values A.space.Y :=
  fun x => onStalk p (C:=LocalRing x)
    (α:=((CategoryStruct.comp A.space.f (𝟙 X)).stalkMap x).hom)
    (A.quotient.d x) (b (A.space.f x))

#print axioms Equations.zero
#print axioms across
end H4.Stacks433.Plane
end
