import H4Eq8ResidualValue
import H4DeformPair

/-! # Recover the given fibre as a prime, keeping its class over the base -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka Desingularization.Blowup
open H4.LM H4.LM.LogModel H4.LM.Truncated H4.Stacks433 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P X Y : Scheme.{0}} {p : P ⟶ Spec (.of k)}

theorem cartier_pull [IsIntegral X] (f : X ⟶ Y) {I : Y.IdealSheafData}
    (h : IsLocallyGeneratedByNonZeroDivisor I) (hn : NonzeroOnComponents (I.comap f)) :
    IsLocallyGeneratedByNonZeroDivisor (I.comap f) := by
  apply cartier_of_spans hn
  intro x
  obtain ⟨U,a,hm,_,ha⟩ := h (f x)
  obtain ⟨D,hD,hx,le⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ f ⁻¹ᵁ U.1 from hm)
  refine ⟨⟨D,hD⟩,(f.appLE U.1 D le).hom a,hx,?_⟩
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ U _ le,ha,Ideal.map_span,Set.image_singleton]

theorem cartier_factor [IsIntegral X] {I J : X.IdealSheafData}
    (ht : IsLocallyGeneratedByNonZeroDivisor (I * J)) (hj : IsLocallyGeneratedByNonZeroDivisor J) :
    IsLocallyGeneratedByNonZeroDivisor I := by
  intro x
  obtain ⟨U,t,hu,_,et⟩ := ht x
  obtain ⟨D,b,hd,_,eb⟩ := hj x
  obtain ⟨O,ho,hx,le⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ U.1 ⊓ D.1 from ⟨hu,hd⟩)
  let R : X.affineOpens := ⟨O,ho⟩
  have h1 : R ≤ U := fun _ h => (le h).1
  have h2 : R ≤ D := fun _ h => (le h).2
  have : Nonempty R.1 := ⟨⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ : ∃ s, (I*J).ideal R = Ideal.span {s} := by
    rw [← (I*J).map_ideal h1,et,Ideal.map_span,Set.image_singleton]; exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ : ∃ a, J.ideal R = Ideal.span {a} := by
    rw [← J.map_ideal h2,eb,Ideal.map_span,Set.image_singleton]; exact ⟨_,rfl⟩
  have ns : s ≠ 0 := by
    intro z
    apply stalkIdeal_ne_bot_of_nonzeroOnComponents _ (effectiveCartierNoComponent _ _ ht) x
    rw [stalkIdeal_eq_map_germ _ _ R hx,hs,z,Ideal.span_singleton_zero,Ideal.map_bot]
  rw [Scheme.IdealSheafData.ideal_mul,Pi.mul_apply,ha,mul_comm] at hs
  obtain ⟨r,_,hr⟩ := Ideal.mem_span_singleton_mul.mp
    (hs.symm ▸ Ideal.subset_span (Set.mem_singleton s) : s ∈ Ideal.span {a} * I.ideal R)
  rw [← hr] at ns hs
  refine ⟨R,r,hx,mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul ns),?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton] at hs
  exact (Ideal.span_singleton_mul_right_inj (left_ne_zero_of_mul ns)).mp hs

variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (d : ℤ) (V W : Source p)

theorem fibre_prime (i : V.Y ⟶ W.Y) [IsClosedImmersion i] (hi : i ≫ₘ W.f = V.f)
    (hc : IsLocallyGeneratedByNonZeroDivisor i.ker) :
    ∃ a : LogModel.Prime W, a.c.i.ker = i.ker ∧ bareValue d a.c.D = bareValue d V := by
  have hd : IsSmoothDivisor (W.f ≫ₘ p) i.ker := by
    refine ⟨hc,?_⟩
    apply (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) i.toImage _).mp
    change Smooth (i.toImage ≫ₘ i.imageι ≫ₘ W.f ≫ₘ p)
    rw [← Category.assoc,i.toImage_imageι,← Category.assoc,hi]
    exact V.smooth
  have : IrreducibleSpace i.ker.subscheme :=
    Function.Surjective.irreducibleSpace i.toImage.continuous i.toImage.surjective
  obtain ⟨a,ha⟩ := prime_of_irreducible (M := W) i.ker hd
  have := a.c.closed
  have := IsClosedImmersion.isIso_lift _ _ ha
  let e := asIso (IsClosedImmersion.lift _ _ ha.le)
  have eq : e.hom ≫ₘ a.c.i = i := IsClosedImmersion.lift_fac ..
  have he : e.hom ≫ₘ a.c.D.f = V.f := by rw [← a.c.overBase,← Category.assoc,eq,hi]
  refine ⟨a,ha,Eq.symm (value_chain d (.rel _ _ (.iso ?_)))⟩
  exact ⟨e,he,.nil⟩

omit [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] in
theorem pull_fibre_cartier {T : Source p} (a : LogModel.Prime T)
    (hc : IsSmoothDivisor (T.f ≫ₘ p) a.c.i.ker)
    (f : W.Y ⟶ T.Y) (gen : f (genericPoint W.Y) = genericPoint T.Y) :
    IsLocallyGeneratedByNonZeroDivisor (a.c.i.ker.comap f) := by
  apply cartier_pull f hc.1
  rw [nonzeroOnComponents_iff,irreducibleComponents_eq_singleton]
  rintro _ (rfl : _ = Set.univ) h
  have := a.c.closed
  have hr : (a.c.i.ker.support : Set T.Y) = Set.range a.c.i := by
    rw [Scheme.Hom.support_ker,a.c.i.isClosedMap.isClosed_range.closure_eq]
  have e := Scheme.IdealSheafData.mem_support_comap.mp (h (Set.mem_univ (genericPoint W.Y)))
  change f (genericPoint W.Y) ∈ (a.c.i.ker.support : Set T.Y) at e
  rw [gen,hr] at e
  exact a.generic_away e

#print axioms cartier_pull
#print axioms cartier_factor
#print axioms fibre_prime
#print axioms pull_fibre_cartier
end H4.LM.Corrected.Pencil.Deformation
end
