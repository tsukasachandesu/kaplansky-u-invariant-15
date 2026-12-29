import H4TowerPlaneFamily

/-! # 普遍入射の局所自明化を Cartesian square として構成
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
local infixr:80 " ≫ₐ𝒇 " => CategoryStruct.comp
namespace Axes
open Shift
variable {L : Line X} (A : Axes L) {g : Y ⟶ family X} [IsClosedImmersion g]
    (cut : Spread.IsZeroScheme g A.universal.eqs)

include cut in
theorem lift_chart {y : X} (i : Ix) (hy : IsUnit (A.x i y)) :
    ∃ U : X.Opens, y ∈ U ∧ ∀ ⦃T : Scheme.{0}⦄ (r : T ⟶ X), (∀ t, r t ∈ U) →
      ∀ b : Free i → Γ(T,⊤), ∃! f : T ⟶ Y,
        f ≫ₐ𝒇 g ≫ₐ𝒇 π X = r ∧ forget i (coord (f ≫ₐ𝒇 g)) = b := by
  obtain ⟨U,hU,h⟩ := A.chart i hy
  refine ⟨U,hU,?_⟩
  intro T r hr b
  obtain ⟨a,⟨e,ha⟩,uniq⟩ := h r hr b
  let u := AffineSpace.homOfVector r a
  have step : u ≫ₐ𝒇 π X = r := AffineSpace.homOfVector_over ..
  have co : coord u = a := coord_vector ..
  obtain ⟨f,hf⟩ := (A.factors cut u).mpr (by rwa [step,co])
  refine ⟨f,⟨by rw [← Category.assoc,hf,step],by rw [hf,co,e]⟩,?_⟩
  rintro l ⟨hl,hb⟩
  apply (cancel_mono g).mp
  rw [hf]
  have at_l := (A.factors cut (l ≫ₐ𝒇 g)).mp ⟨l,rfl⟩
  rw [Category.assoc,hl] at at_l
  have c := uniq (coord (l ≫ₐ𝒇 g)) ⟨hb,at_l⟩
  exact AffineSpace.hom_ext (by change _ ≫ₐ𝒇 π X = _ ≫ₐ𝒇 π X;rw [Category.assoc,hl,step])
    (fun j => congrFun (c.trans co.symm) j)

include cut in
/-- The preimage of a pivot chart is affine space of dimension 49 over
that open. The assertion holds as an isomorphism of schemes. -/
theorem affine_chart {y : X} (i : Ix) (hy : IsUnit (A.x i y)) :
    ∃ U : X.Opens, y ∈ U ∧ ∃ h : AffineSpace (Free i) U.toScheme ⟶ Y,
      IsPullback h (AffineSpace (Free i) U.toScheme ↘ U.toScheme) (g ≫ₐ𝒇 π X) U.ι := by
  obtain ⟨U,hU,sol⟩ := A.lift_chart cut i hy
  let B := AffineSpace (Free i) U.toScheme
  let p := (B ↘ U.toScheme)
  obtain ⟨h,⟨hp,he⟩,-⟩ := sol (p ≫ₐ𝒇 U.ι) (fun t => (p t).property)
    (AffineSpace.coord U.toScheme)
  have read_off {T : Scheme.{0}} (l : T ⟶ B) :
      forget i (coord ((l ≫ₐ𝒇 h) ≫ₐ𝒇 g)) = coord l := by
    rw [Category.assoc]
    exact congrArg (fun a => fun j => l.appTop (a j)) he
  refine ⟨U,hU,h,IsPullback.mk' hp ?_ ?_⟩
  · intro T a b eq e
    exact AffineSpace.hom_ext e (fun j =>
      congrFun (by rw [← read_off a,← read_off b,eq] : coord a = coord b) j)
  intro T f r e
  let c := forget i (coord (f ≫ₐ𝒇 g))
  let l := AffineSpace.homOfVector r c
  have hr : l ≫ₐ𝒇 p = r := AffineSpace.homOfVector_over ..
  refine ⟨l,?_,hr⟩
  have u := sol (r ≫ₐ𝒇 U.ι) (fun t => (r t).property) c
  exact u.unique (y₁:=l ≫ₐ𝒇 h) (y₂:=f)
    ⟨by rw [Category.assoc,hp,← Category.assoc,hr],(read_off l).trans (coord_vector r c)⟩ ⟨e,rfl⟩
end Axes

#print axioms Axes.lift_chart
#print axioms Axes.affine_chart
end H4.Stacks433.Plane
end
