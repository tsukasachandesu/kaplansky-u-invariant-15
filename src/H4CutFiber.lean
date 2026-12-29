import H4CoordinateCuts
import H4LowLocalization

/-! Coordinate sections as prime cycles on the generic fiber. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts
open QuadricCycle.Chart H4.Generic H4.Generic.Cycles
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 260000

variable {F E : Type} [Field F] [Field E] {m : ℕ}

theorem sliceBaseChange_x (a : Fin (m+3) → F) (E : Type) [Field E] [Algebra F E]
    (i : Fin (m+3)) :
    sliceBaseChange a E (1 ⊗ₜ[F] x a i) = x (algebraMap F E ∘ a) i := by
  change Ideal.Quotient.mk (defining (algebraMap F E ∘ a) lastForm)
    (MvPolynomial.algebraTensorAlgEquiv F E (1 ⊗ₜ[F] (MvPolynomial.X i : MvPolynomial _ F))) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul,one_smul,MvPolynomial.map_X]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem sliceBaseChange_iso (a : Fin (m+3) → F) (E : Type) [Field E] [Algebra F E] :
    IsIso (Spec.map (CommRingCat.ofHom (R := E ⊗[F] R a) (S := R (algebraMap F E ∘ a))
      (sliceBaseChange a E).toRingHom)) := by
  let f : CommRingCat.of (E ⊗[F] R a) ⟶ CommRingCat.of (R (algebraMap F E ∘ a)) :=
    CommRingCat.ofHom (sliceBaseChange a E).toRingHom
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr (sliceBaseChange a E).bijective
  change IsIso (Spec.map f)
  infer_instance

section Extension
variable (a : Fin (m+3) → F) (g : Spec (.of E) ⟶ Spec (.of F))

abbrev extForm := (Spec.preimage g).hom ∘ a

theorem ext_ne (ha : ∀ i, a i ≠ 0) : ∀ i, extForm a g i ≠ 0 :=
  fun i => (map_ne_zero _).mpr (ha i)

local instance open_slice : IsOpenImmersion (into_projective a lastForm) := by
  rw [← sliceIso_ι]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
def extendedOpen : Spec (.of (R (extForm a g))) ⟶ pullback g (projectBase a) := by
  let := (Spec.preimage g).hom.toAlgebra
  exact Spec.map (CommRingCat.ofHom (sliceBaseChange a E).toRingHom) ≫ₛ
    (pullbackSpecIso F E (R a)).inv ≫ₛ
    pullback.map _ _ g (projectBase a) (𝟙 _) (into_projective a lastForm) (𝟙 _)
      (by rw [Category.comp_id,Category.id_comp]; exact Spec.map_preimage g)
      (by rw [Category.comp_id,chart_over_base]; rfl)

set_option backward.isDefEq.respectTransparency false in
instance extendedOpen_immersion : IsOpenImmersion (extendedOpen a g) := by
  let := (Spec.preimage g).hom.toAlgebra
  have := sliceBaseChange_iso a E
  unfold extendedOpen
  infer_instance

theorem cut_codim (p : Spec (.of (R (extForm a g)))) :
    Order.coheight (extendedOpen a g p) = p.asIdeal.height := by
  rw [coheight_eq_of_isOpenImmersion,idealHeight_eq_coheight]

set_option backward.isDefEq.respectTransparency false in
theorem avoids [CharZero F] [IsIntegral (projective a)] (ha : ∀ i, a i ≠ 0)
    (p : Spec (.of (R (extForm a g)))) (hp : x (extForm a g) 0 ∈ p.asIdeal) :
    pullback.snd g (projectBase a) (extendedOpen a g p) ≠ genericPoint (projective a) := by
  let := (Spec.preimage g).hom.toAlgebra
  have := domain ha
  have : IrreducibleSpace (affine a lastForm) := by unfold affine; infer_instance
  intro h
  rw [← Scheme.Hom.comp_apply,extendedOpen,Category.assoc,Category.assoc,pullback.map,pullback.lift_snd,
    pullbackSpecIso_inv_snd_assoc,← Category.assoc, Scheme.Hom.comp_apply,
    ← genericPoint_eq_of_isOpenImmersion (into_projective a lastForm)] at h
  have e := (into_projective a lastForm).isOpenEmbedding.injective h
  change _ = genericPoint (Spec (.of (R a))) at e
  rw [genericPoint_eq_bot_of_affine] at e
  apply first_ne a ha
  change x a 0 ∈ (⊥ : PrimeSpectrum (R a)).asIdeal
  rw [← e]
  change sliceBaseChange a E (1 ⊗ₜ[F] x a 0) ∈ p.asIdeal
  rw [sliceBaseChange_x]
  exact hp
end Extension


section Representatives
variable [CharZero F] (a : Fin (m+5) → F) (ha : ∀ i, a i ≠ 0)
  (g : Spec (.of E) ⟶ Spec (.of F))

def hyperplane (ha : ∀ i, a i ≠ 0) : ↥(pullback g (projectBase a)) := by
  let := (Spec.preimage g).hom.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have := domain (b := tail (extForm a g)) (fun i => ext_ne a g ha i.succ)
  exact extendedOpen a g ⟨RingHom.ker (cut (extForm a g)), RingHom.ker_isPrime (cut (extForm a g))⟩

def doubleCut (ha : ∀ i, a i ≠ 0) : ↥(pullback g (projectBase a)) := by
  let := (Spec.preimage g).hom.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have := domain (b := tail (tail (extForm a g))) (fun i => ext_ne a g ha i.succ.succ)
  exact extendedOpen a g ⟨RingHom.ker (twice (extForm a g)), RingHom.ker_isPrime (twice (extForm a g))⟩

theorem hyperplane_codim : Order.coheight (hyperplane a g ha) = 1 := by
  let := (Spec.preimage g).hom.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  erw [hyperplane,cut_codim a g]
  exact cut_height _ (ext_ne a g ha)

theorem doubleCut_codim : Order.coheight (doubleCut a g ha) = 2 := by
  let := (Spec.preimage g).hom.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  erw [doubleCut,cut_codim a g]
  exact twice_height _ (ext_ne a g ha)

variable [IsIntegral (projective a)]

theorem hyperplane_avoids :
    pullback.snd g (projectBase a) (hyperplane a g ha) ≠ genericPoint (projective a) := by
  unfold hyperplane
  apply avoids a g ha
  exact cut_zero (extForm a g)

theorem doubleCut_avoids :
    pullback.snd g (projectBase a) (doubleCut a g ha) ≠ genericPoint (projective a) := by
  unfold doubleCut
  apply avoids a g ha
  change cut (tail (extForm a g)) (cut (extForm a g) (x (extForm a g) 0)) = 0
  rw [cut_zero,map_zero]

end Representatives


section Generation

open H4.Generic.Cycles.Product

/-- A Chow calculation on prime cycles. The representative is fixed. -/
def Spans {Y : Scheme.{0}} (k : ℕ) (u : Y) : Prop :=
  ∀ y : Y, Order.coheight y = k → ∃ n : ℤ, prime 0 y = n • prime 0 u

theorem generated_of_spans_at {r : ℤ} {V Y : Scheme.{0}} [IsIntegral V] [IsIntegral Y]
    (v : V ⟶ Spec (.of F)) (s : Y ⟶ Spec (.of F)) {k : ℕ} {u : fiber v s}
    (d : Order.coheight u = k)
    (h : pullback.snd (eta V ≫ₛ v) s u ≠ genericPoint Y)
    (gen : ∀ y : fiber v s, Order.coheight y = k → ∃ n : ℤ, prime r y = n • prime r u) :
    Low.GeneratedAt v s k r := by
  classical
  refine ⟨Finsupp.single u 1,Low.single_hom d,?_,?_⟩
  · intro t ht
    by_cases e : t = u
    · exact e.symm ▸ h
    · exact (ht (Finsupp.single_eq_of_ne e)).elim
  · intro z hz
    have hz' : cl r z ∈ AddSubgroup.zmultiples (prime r u) := by
      apply Low.of_primes
      intro t ht
      obtain ⟨n,hn⟩ := gen t (hz t ht)
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n,hn.symm⟩
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hz'
    exact ⟨n,hn.symm⟩

theorem generated_of_spans {V Y : Scheme.{0}} [IsIntegral V] [IsIntegral Y]
    (v : V ⟶ Spec (.of F)) (s : Y ⟶ Spec (.of F)) {k : ℕ} {u : fiber v s}
    (d : Order.coheight u = k)
    (h : pullback.snd (eta V ≫ₛ v) s u ≠ genericPoint Y)
    (gen : Spans k u) : Low.Generated v s k :=
  generated_of_spans_at v s d h gen

/-- Generation in degrees one and two by the coordinate sections.
The first component is proved separately in H4DivisorGeneration.
The quantifier ranges over field extensions, including function fields. -/
def SectionGeneration : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {n : ℕ}, 9 ≤ n+5 →
    ∀ (b : Fin (n+5) → K) (hb : ∀ i, b i ≠ 0)
      {L : Type} [Field L] (f : Spec (.of L) ⟶ Spec (.of K)),
      Spans 1 (hyperplane b f hb) ∧ Spans 2 (doubleCut b f hb)
end Generation

#print axioms generated_of_spans
#print axioms hyperplane_codim
#print axioms doubleCut_codim
#print axioms hyperplane_avoids
#print axioms doubleCut_avoids
end Kap15.H4Coordinates.Cuts
end
