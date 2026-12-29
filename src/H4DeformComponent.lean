import H4DeformDifference

/-! # The scheme over a component of the centre

We compare the given prime with the *whole* inverse image of its base component.
Maximality in the exceptional divisor gives surjectivity; reducedness of the
inverse image is needed to turn that statement into a cartesian square.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open H4.LM H4.LM.LogModel Desingularization.Blowup
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {M V Z : Source p} {J : V.Y.IdealSheafData} {π : M.Y ⟶ total V}
  {e : Prime M} {C : Set (exceptionalIdeal π (centreIdeal V J)).subscheme}

theorem exceptional_square_eq
    (he : Set.range e.c.i = (exceptionalIdeal π (centreIdeal V J)).subschemeι '' C)
    (i : Z.Y ⟶ J.subscheme) (r : e.c.D.Y ⟶ Z.Y)
    (hr : r ≫ₘ i ≫ₘ J.subschemeι = e.c.i ≫ₘ π ≫ₘ down V) :
    e.c.i ≫ₘ π = r ≫ₘ i ≫ₘ centreι V J := by
  let f := e.c.i ≫ₘ π
  have h : (zeroSection V).ker ≤ f.ker := by
    rw [← Scheme.Hom.ker_comp_of_isIso (𝟙 _) f, Scheme.Hom.ker_comp,
      Scheme.Hom.ker_eq_bot_of_isIso (𝟙 _), Scheme.IdealSheafData.le_map_iff_comap_le,
      le_bot_iff, ← Scheme.IdealSheafData.support_eq_top_iff, Scheme.IdealSheafData.support_comap]
    refine top_unique fun x _ => ?_
    apply (zeroSection V).range_subset_ker_support
    apply centre_support_le V J
    have hx : e.c.i x ∈ ((centreIdeal V J).comap π).support := by
      change e.c.i x ∈ ((exceptionalIdeal π (centreIdeal V J)).support : Set M.Y)
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.image_subset_range _ _ (he ▸ Set.mem_range_self x)
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  let u := IsClosedImmersion.lift (zeroSection V) f h
  have hu : u ≫ₘ zeroSection V = f := IsClosedImmersion.lift_fac ..
  have eu : r ≫ₘ i ≫ₘ J.subschemeι = u := by
    rw [hr, ← Category.assoc, ← show u ≫ₘ zeroSection V = e.c.i ≫ₘ π from hu,
      Category.assoc, zeroSection_down, Category.comp_id]
  unfold centreι
  rw [← Category.assoc i, ← Category.assoc r, eu, hu]

/-- The comparison is the canonical lift of the given pair `(e.c.i, r)`. -/
theorem prime_square {X : Scheme.{0}} {K : X.IdealSheafData} {f : M.Y ⟶ X}
    {T : Set (exceptionalIdeal f K).subscheme}
    (hC : T ∈ irreducibleComponents (exceptionalIdeal f K).subscheme)
    (he : Set.range e.c.i = (exceptionalIdeal f K).subschemeι '' T)
    (j : Z.Y ⟶ X) [IsClosedImmersion j] (hj : K ≤ j.ker) (r : e.c.D.Y ⟶ Z.Y)
    (w : e.c.i ≫ₘ f = r ≫ₘ j) [IsIntegral (pullback f j)] :
    IsPullback e.c.i r f j := by
  let E := exceptionalIdeal f K
  let a := pullback.fst f j
  let l := pullback.lift e.c.i r w
  have hl : l ≫ₘ a = e.c.i := pullback.lift_fst ..
  have hk : E.subschemeι.ker ≤ a.ker := by
    rw [E.ker_subschemeι, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    exact Scheme.IdealSheafData.comap_mono f hj
  let b := IsClosedImmersion.lift E.subschemeι a hk
  have hb : b ≫ₘ E.subschemeι = a := IsClosedImmersion.lift_fac ..
  have sub : T ⊆ Set.range b := by
    intro x hx
    obtain ⟨y, hy⟩ : E.subschemeι x ∈ Set.range e.c.i := he.symm ▸ ⟨x,hx,rfl⟩
    refine ⟨l y, E.subschemeι.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hb, ← Scheme.Hom.comp_apply, hl, hy]
  have irr : IsIrreducible (Set.range b) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ b.continuous.continuousOn
  have : Surjective l := by
    rw [surjective_iff]
    intro t
    obtain ⟨y,hy⟩ : E.subschemeι (b t) ∈ Set.range e.c.i := by
      rw [he]
      exact ⟨_, hC.2 irr sub (Set.mem_range_self t), rfl⟩
    refine ⟨y, a.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hl, hy, ← Scheme.Hom.comp_apply, hb]
  have : IsClosedImmersion (l ≫ₘ a) := by rw [hl]; exact e.c.closed
  have := IsClosedImmersion.of_comp l a
  have := isIso_of_isClosedImmersion_of_surjective l
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso l) hl (pullback.lift_snd ..)

theorem component_of_integral_preimage
    (hC : C ∈ irreducibleComponents (exceptionalIdeal π (centreIdeal V J)).subscheme)
    (he : Set.range e.c.i = (exceptionalIdeal π (centreIdeal V J)).subschemeι '' C)
    (i : Z.Y ⟶ J.subscheme) [IsClosedImmersion i] (r : e.c.D.Y ⟶ Z.Y)
    (hr : r ≫ₘ i ≫ₘ J.subschemeι = e.c.i ≫ₘ π ≫ₘ down V)
    [IsIntegral (pullback π (i ≫ₘ centreι V J))] :
    IsPullback e.c.i r π (i ≫ₘ centreι V J) := by
  exact prime_square (Z := Z) hC he _ (i.le_ker_comp (centreι V J)) r (exceptional_square_eq he i r hr)

#print axioms prime_square
#print axioms exceptional_square_eq
#print axioms component_of_integral_preimage

end H4.LM.Corrected.Pencil.Deformation
