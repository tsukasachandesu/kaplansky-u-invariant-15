import H4Eq10Height
import H4TowerPlaneStalk

/-! # 滑らかな全零スキームを開閉な整成分に分ける -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)} {L : Line X}
    {d : Fin 8 → k} {a : Axis → Values X} {i : Y ⟶ X}
open Spread Transverse
variable {c : Fin 3 → k}
open LocalCut Hironaka H4.Work.T17 H4.LM.BaseChange
open scoped Classical
open Work.T10

theorem branch [IsClosedImmersion i] (p : X ⟶ Spec (.of k)) [Smooth (i ≫ₘ p)]
    {x : X} (hx : x ∈ Set.range i) :
    ∃! z : X, maximalIn (Set.range i) z ∧ x ∈ closure {z} := by
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨y,hy,ey⟩ := component_point (W:=Y) ⟨_,irreducibleComponent_mem_irreducibleComponents t⟩
  have ht : t ∈ closure {y} := ey.symm ▸ mem_irreducibleComponent
  refine ⟨i y,⟨(maximal_range y).mpr hy,((specializes_iff_mem_closure.mpr ht).map i.continuous).mem_closure⟩,?_⟩
  rintro z ⟨hz,hzt⟩
  obtain ⟨b,rfl⟩ := hz.1
  have ho := isClopen_irreducibleComponent_of_smooth _ (show Smooth (i ≫ₘ p) from inferInstance)
    (generic_component hy)
  have e : b ⤳ t := i.isEmbedding.isInducing.specializes_iff.mp
    (specializes_iff_mem_closure.mpr hzt)
  have eq : y ⤳ b := specializes_iff_mem_closure.mpr (e.mem_open ho.isOpen ht)
  exact (hz.2 _ ⟨y,rfl⟩ (eq.map i.continuous)).symm

variable {P : Scheme.{0}} {q : P ⟶ Spec (.of k)} (W : Source q)
    {g : Y ⟶ W.Y} [IsClosedImmersion g] [Smooth (g ≫ₘ W.f ≫ₘ q)]

theorem piece {ι : Type} {s : ι → Values W.Y} (eq : Plane.Equations g s)
    {z : W.Y} (hz : maximalIn (Set.range g) z) :
    ∃ (J : Source q) (r : J.Y ⟶ W.Y), IsClosedImmersion r ∧ r ≫ₘ W.f = J.f ∧
      r (genericPoint J.Y) = z ∧ Set.range r = closure {z} ∧ Plane.Equations r s := by
  obtain ⟨y,rfl⟩ := hz.1
  have hy := (maximal_range y).mp hz
  have T := generic_component hy
  have hc := isClopen_irreducibleComponent_of_smooth _ (show Smooth (g ≫ₘ W.f ≫ₘ q) from
    inferInstance) T
  let U : Y.Opens := ⟨closure {y},hc.isOpen⟩
  have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _
    (by rw [U.range_ι]; exact hc.isClosed)
  let r := U.ι ≫ₘ g
  have : Smooth (r ≫ₘ W.f ≫ₘ q) := by unfold r; rw [Category.assoc]; infer_instance
  have : IrreducibleSpace U.toScheme := Subtype.irreducibleSpace T.1
  have := isReduced_of_smooth (r ≫ₘ W.f ≫ₘ q)
  have := isIntegral_of_irreducibleSpace_of_isReduced U.toScheme
  let J : Source q := {
    Y := U.toScheme
    f := r ≫ₘ W.f
    smooth := by rw [Category.assoc]; infer_instance
    compact := by rw [Category.assoc]; infer_instance
    qp := by
      obtain ⟨n,j,hj,e⟩ := W.qp
      exact ⟨n,r ≫ₘ j,inferInstance,by simp only [Category.assoc,e]⟩ }
  have ev : r (genericPoint J.Y) = g y := by
    apply hz.2 _ ⟨U.ι _,rfl⟩
    let t : U.toScheme := ⟨y,subset_closure (Set.mem_singleton _)⟩
    exact (genericPoint_specializes t).map r.continuous
  refine ⟨J,r,inferInstance,rfl,ev,?_,?_⟩
  · have he := ((genericPoint_spec J.Y).image r.continuous).def
    rw [Set.image_univ,r.isClosedMap.isClosed_range.closure_eq,ev] at he
    exact he.symm
  intro t
  change RingHom.ker ((U.ι ≫ₘ g).stalkMap t).hom = _
  rw [Scheme.Hom.stalkMap_comp,CommRingCat.hom_comp,
    RingHom.ker_comp_of_injective _ ((ConcreteCategory.isIso_iff_bijective _).mp
      (stalkIso U.ι t)).injective]
  exact eq _

theorem piece_dim {J : Source q} (r : J.Y ⟶ W.Y) [IsClosedImmersion r]
    {z : W.Y} (e : r (genericPoint J.Y) = z) {n : ℕ} (cod : Order.coheight z = n) :
    W.dim = J.dim + n := by
  have ht := Low.height_add (W.f ≫ₘ q) z
  rw [cod,← e,closed_height] at ht
  unfold Source.dim
  rw [← ht,ENat.toNat_add J.finiteDim (by simp),ENat.toNat_natCast]

#print axioms piece
#print axioms piece_dim
end H4.Stacks433.Eq10
end
