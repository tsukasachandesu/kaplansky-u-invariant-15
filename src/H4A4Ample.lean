import H4BertiniForms
import H4A4Atlas

/-! # 底の準射影埋め込みから各座標近傍を切り出す斉次式を選ぶ -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

open H4.LM.LogModel H4.LM.Bertini H4.LM.Bertini.Forms
namespace Clearing
set_option backward.isDefEq.respectTransparency false

section
variable {R σ : Type} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    (A : ℕ → σ) [GradedRing A] {d : ℕ} {X : Scheme.{0}} [IsIntegral X] (i : X ⟶ Proj A)

private def pull (a b : A d) (z : X) (h : i z ∈ Proj.basicOpen A b.val) : LocalRing z :=
  i.stalkMap z (value A a b (i z) h)

private theorem pull_generic (a b : A d) (z : X) (h : i z ∈ Proj.basicOpen A b.val)
    (hη : i (genericPoint X) ∈ Proj.basicOpen A b.val) :
    atGeneric z (pull A i a b z h) = pull A i a b (genericPoint X) hη := by
  unfold pull value
  rw [i.germ_stalkMap_apply,i.germ_stalkMap_apply]
  exact germ_of_section (genericPoint_specializes z) h _

omit [IsIntegral X] in
private theorem pull_unit (a b : A d) (z : X) (h : i z ∈ Proj.basicOpen A b.val) :
    IsUnit (pull A i a b z h) ↔ i z ∈ Proj.basicOpen A a.val := by
  exact (isUnit_map_iff (i.stalkMap z).hom _).trans (value_unit A a b (i z) h)

end

attribute [local instance] MvPolynomial.gradedAlgebra

theorem cover_ratios [CompactSpace P] {q : P ⟶ Spec (.of k)} (qp : H4.LM.QuasiProjective q)
    (π : Y ⟶ P) [Surjective π] [IsIntegral Y] (i : P ⟶ X) (c : Covered p n) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → P.Opens) (H : ι → Rat Y) (F : ι → Frame p n),
      (∀ a, V a ≤ i ⁻¹ᵁ (F a).V) ∧ (∀ y : P, ∃ a, y ∈ V a) ∧
      ∀ a b (z : Y), π z ∈ V b → ∃ f : LocalRing z, atGeneric z f = (H a / H b).val ∧
        (IsUnit f ↔ π z ∈ V a) := by
  classical
  obtain ⟨m,j,hj,_⟩ := qp
  let A := MvPolynomial.homogeneousSubmodule (Fin (m+1)) k
  choose F hF using fun y : P => c (i y)
  obtain ⟨S,D,f,le,mem,cov⟩ := cover A j (fun y => i ⁻¹ᵁ (F y).V) hF
  let V (a : S) := j ⁻¹ᵁ Proj.basicOpen A (f a).val
  let u : Y ⟶ Proj A := π ≫ₘ j
  let η := genericPoint Y
  have hη (a : S) : u η ∈ Proj.basicOpen A (f a).val := by
    obtain ⟨x,hx⟩ := Scheme.Hom.surjective π a.val
    apply (genericPoint_specializes x).mem_open (π ⁻¹ᵁ V a).isOpen
    change π x ∈ V a
    rw [hx]
    exact mem a
  obtain ⟨t,ht⟩ := cov (π η)
  let H (a : S) : Rat Y := ((pull_unit A u (f a) (f t) η ht).mpr (hη a)).unit
  refine ⟨S,inferInstance,V,H,fun a => F a.val,le,cov,?_⟩
  intro a b z hz
  refine ⟨pull A u (f a) (f b) z hz,?_,pull_unit A u _ _ z hz⟩
  rw [pull_generic A u _ _ z hz (hη b)]
  have e : pull A u (f a) (f b) η (hη b) * (H b).val = (H a).val := by
    change (u.stalkMap η).hom (value A (f a) (f b) _ _) *
      (u.stalkMap η).hom (value A (f b) (f t) _ _) =
      (u.stalkMap η).hom (value A (f a) (f t) _ _)
    rw [← map_mul,H4.LM.Bertini.Forms.cocycle]
  apply (H b).isUnit.mul_left_inj.mp
  rw [e,← Units.val_mul,div_mul_cancel]

end Clearing
#print axioms Clearing.cover_ratios

end H4.Stacks433.Cotangent
end
