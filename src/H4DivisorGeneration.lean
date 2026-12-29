import H4OpenTensor
import H4FirstBoundary
import H4LowFlag

/-! Divisor classes of quadrics after arbitrary field extension. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts
open QuadricCycle.Chart H4.Generic H4.Generic.Cycles
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 500000

variable {F E : Type} [Field F] [Field E] {m : ℕ}
  (a : Fin (m+5) → F) (g : Spec (.of E) ⟶ Spec (.of F))

local instance sliceOpen (l : Fin (m+5) → F) : IsOpenImmersion (into_projective a l) := by
  rw [← sliceIso_ι]
  infer_instance

theorem slice_range (l : Fin (m+5) → F) :
    (into_projective a l).opensRange = Proj.basicOpen (pieces a) (lin a l) := by
  apply SetLike.ext'
  change Set.range (into_projective a l) = _
  rw [← sliceIso_ι]
  let U := Proj.basicOpen (pieces a) (lin a l)
  have h := (Scheme.Hom.opensRange_comp_of_isIso (sliceIso a l).hom U.ι).trans U.opensRange_ι
  exact congrArg (fun V : (projective a).Opens => (V : Set (projective a))) h

set_option backward.isDefEq.respectTransparency false in
theorem extended_range :
    (extendedOpen a g).opensRange = pullback.snd g (projectBase a) ⁻¹ᵁ standardOpen a := by
  let := (Spec.preimage g).hom.toAlgebra
  have := sliceBaseChange_iso a E
  unfold extendedOpen
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso, range_map,
      slice_range]

set_option backward.isDefEq.respectTransparency false in
theorem coord_mem (i : Fin (m+5)) (p : Spec (.of (R (extForm a g)))) :
    pullback.snd g (projectBase a) (extendedOpen a g p) ∈ Proj.basicOpen (pieces a) (lin a (Pi.single i 1)) ↔
      x (extForm a g) i ∉ p.asIdeal := by
  let := (Spec.preimage g).hom.toAlgebra
  rw [← Scheme.Hom.comp_apply,extendedOpen,Category.assoc,Category.assoc,pullback.map,
    pullback.lift_snd,pullbackSpecIso_inv_snd_assoc,← Category.assoc,Scheme.Hom.comp_apply]
  erw [coord_on_last a i]
  change sliceBaseChange a E (1 ⊗ₜ[F] x a i) ∉ p.asIdeal ↔ _
  rw [sliceBaseChange_x]
  rfl

theorem first_mem (p : Spec (.of (R (extForm a g)))) :
    pullback.snd g (projectBase a) (extendedOpen a g p) ∈ firstOpen a ↔
      x (extForm a g) 0 ∉ p.asIdeal :=
  coord_mem a g 0 p

variable [CharZero F]

set_option backward.isDefEq.respectTransparency false in
theorem boundary_unique (ha : ∀ i, a i ≠ 0) [IsIntegral (pullback g (projectBase a))]
    (z : ↥(pullback g (projectBase a))) (hz : Order.coheight z = 1)
    (h : pullback.snd g (projectBase a) z ∉ firstOpen a) : z = hyperplane a g ha := by
  have hm := boundary_in_last a ha (pullback.snd g (projectBase a)) z hz h
  have hr : z ∈ (extendedOpen a g).opensRange := by rw [extended_range]; exact hm
  change z ∈ Set.range (extendedOpen a g) at hr
  obtain ⟨p,rfl⟩ := hr
  let := (Spec.preimage g).hom.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let b := extForm a g
  have hb := ext_ne a g ha
  have := domain (b := tail b) (fun i => hb i.succ)
  have := RingHom.ker_isPrime (cut b)
  have hc : x b 0 ∈ p.asIdeal := not_not.mp (mt (first_mem a g p).mpr h)
  have le : RingHom.ker (cut b) ≤ p.asIdeal := by
    rw [cut_kernel, Ideal.span_le]
    exact Set.singleton_subset_iff.mpr hc
  have eq : RingHom.ker (cut b) = p.asIdeal := by
    by_contra ne
    have lt := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne le ne)
    have hh := (cut_codim a g p).symm.trans hz
    rw [cut_height b hb,hh] at lt
    norm_num at lt
  unfold hyperplane
  apply congrArg (extendedOpen a g)
  exact PrimeSpectrum.ext eq.symm

set_option backward.isDefEq.respectTransparency false in
/-- In at least five variables, every prime divisor is rationally equivalent
to an integral multiple of the fixed section X₀ = 0. -/
theorem spans_one (ha : ∀ i, a i ≠ 0) : Spans 1 (hyperplane a g ha) := by
  have := projectBase_geometricallyIntegral a ha
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst g (projectBase a))
  have := Kap15.LowFlag.proper a
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst g (projectBase a))
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.fst g (projectBase a))
  have : AlgebraicGeometry.IsNoetherian (pullback g (projectBase a)) := ⟨⟩
  have e := factorial_inverse_image (A := RingOf a firstForm) g (projectBase a)
    (into_projective a firstForm) (chart_over_base a firstForm)
    (by let := (Spec.preimage g).hom.toAlgebra; exact first_tensor a ha E)
  dsimp only at e
  rw [slice_range] at e
  obtain ⟨hU,hu,hf⟩ := e
  intro y hy
  exact Low.divisor_generation hu _ (boundary_unique a g ha) y (by simpa using hy)

/-- The outstanding calculation in codimension two. -/
def SquareGeneration : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {n : ℕ}, 9 ≤ n+5 →
    ∀ (b : Fin (n+5) → K) (hb : ∀ i, b i ≠ 0)
      {L : Type} [Field L] (f : Spec (.of L) ⟶ Spec (.of K)),
      Spans 2 (doubleCut b f hb)

theorem sectionGeneration_of_squares (h : SquareGeneration) : SectionGeneration := by
  intro K _ _ n hn b hb L _ f
  exact ⟨spans_one b f hb,h hn b hb f⟩

#print axioms spans_one
#print axioms sectionGeneration_of_squares
end Kap15.H4Coordinates.Cuts
end
