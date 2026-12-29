import H4FirstBoundary
import H4QuadricEmbedding

/-! The graded quotient by the first coordinate and its projective closed immersion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Kap15.H4Coordinates.Cuts
open QuadricCycle.Chart MvPolynomial
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {m : ℕ}

private def drop : MvPolynomial (Fin (m+1)) F →+* MvPolynomial (Fin m) F :=
  Polynomial.constantCoeff.comp (MvPolynomial.finSuccEquiv F m).toRingEquiv.toRingHom

private theorem drop_C (c : F) : drop (m := m) (C c) = C c := by
  simp [drop, MvPolynomial.finSuccEquiv_apply]

private theorem drop_zero : drop (m := m) (X 0 : MvPolynomial _ F) = 0 := by
  simp [drop, finSuccEquiv_X_zero]

private theorem drop_succ (i : Fin m) : drop (X i.succ : MvPolynomial _ F) = X i := by
  simp [drop, finSuccEquiv_X_succ]

private theorem drop_onto : Function.Surjective (drop (m := m) (F := F)) := by
  intro y
  refine ⟨(MvPolynomial.finSuccEquiv F m).symm (Polynomial.C y),?_⟩
  simp [drop]

private theorem drop_dvd (x : MvPolynomial (Fin (m+1)) F) (h : drop x = 0) :
    X 0 ∣ x := by
  let e := MvPolynomial.finSuccEquiv F m
  have hx : Polynomial.X ∣ e x := Polynomial.X_dvd_iff.mpr h
  rw [← finSuccEquiv_X_zero] at hx
  change e (X 0) ∣ e x at hx
  simpa using map_dvd e.symm hx

variable (a : Fin (m+5) → F)
private theorem drop_eqn : drop (eqn a) = eqn (tail a) := by
  rw [eqn, Fin.sum_univ_succ]
  simp only [map_add,map_sum,map_mul,drop_C,drop_zero,drop_succ,pow_two,mul_zero,zero_add]
  simp [eqn,tail, pow_two]

def coneCut : pieces a →+*ᵍ pieces (tail a) where
  toRingHom := Ideal.Quotient.lift (equationIdeal a)
    ((Ideal.Quotient.mk (equationIdeal (tail a))).comp drop) (by
      intro x hx
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have h := Ideal.mem_map_of_mem drop hx
      rw [equationIdeal, Ideal.map_span,Set.image_singleton,drop_eqn] at h
      exact h)
  map_mem {i x} hx := by
    obtain ⟨p,hp,rfl⟩ := (show x ∈ pieces a i from hx)
    exact ⟨drop p, IsHomogeneous.finSuccEquiv_coeff_isHomogeneous hp 0 i (zero_add _),rfl⟩

theorem coneCut_mk (p : MvPolynomial (Fin (m+5)) F) :
    coneCut a (Ideal.Quotient.mk (equationIdeal a) p) =
    Ideal.Quotient.mk (equationIdeal (tail a)) (drop p) := rfl

theorem coneCut_onto : Function.Surjective (coneCut a) := by
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨q,rfl⟩ := drop_onto p
  exact ⟨Ideal.Quotient.mk _ q,rfl⟩

theorem coneCut_zero : coneCut a (lin a firstForm) = 0 := by
  rw [lin,firstSlice,coneCut_mk,drop_zero,map_zero]

theorem coneCut_succ (i : Fin (m+4)) :
    coneCut a (lin a (Pi.single i.succ 1)) = lin (tail a) (Pi.single i 1) := by
  rw [lin,coneCut_mk,lin]
  simp [slice,Pi.single_apply,drop_succ]

theorem coneCut_kernel : RingHom.ker (coneCut a) = Ideal.span {lin a firstForm} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (coneCut_zero a)))
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change coneCut a (Ideal.Quotient.mk (equationIdeal a) p) = 0 at hx
  rw [coneCut_mk,Ideal.Quotient.eq_zero_iff_mem,equationIdeal,←drop_eqn a] at hx
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨r,rfl⟩ := drop_onto q
  have hd := drop_dvd (p - eqn a * r) (by rw [map_sub,map_mul,hq,sub_self])
  have hm := map_dvd (Ideal.Quotient.mk (equationIdeal a)) hd
  have hz : Ideal.Quotient.mk (equationIdeal a) (eqn a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_sub,map_mul,hz,zero_mul,sub_zero] at hm
  rw [lin,firstSlice,Ideal.mem_span_singleton]
  exact hm

theorem coneCut_irrelevant :
    HomogeneousIdeal.irrelevant (pieces (tail a)) ≤
      (HomogeneousIdeal.irrelevant _).map (coneCut a) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro i hi x hx
  obtain ⟨y,rfl⟩ := coneCut_onto a x
  have he : coneCut a (DirectSum.decompose (pieces a) y i) = coneCut a y := by
    rw [GradedRingHom.map_directSumDecompose (pieces a) (pieces (tail a)) (coneCut a),
      DirectSum.decompose_of_mem_same (pieces (tail a)) (show coneCut a y ∈ pieces (tail a) i from hx)]
  rw [← he]
  exact Ideal.mem_map_of_mem (coneCut a)
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hi (SetLike.coe_mem _))

def insertZero : projective (tail a) ⟶ projective a :=
  Proj.map (coneCut a) (coneCut_irrelevant a)

instance insertZero_closed : IsClosedImmersion (insertZero a) :=
  CorrectedChow.isClosedImmersion_projMap_of_surjective _ _ (coneCut_onto a)

theorem insertZero_base : insertZero a ≫ₛ projectBase a = projectBase (tail a) := by
  let φ := coneCut a
  have h := coneCut_irrelevant a
  apply (Proj.mapAffineOpenCover φ h).openCover.hom_ext
  intro t
  change _ ≫ₛ Proj.map φ h ≫ₛ projectBase a = _
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f,
    Proj.awayι_comp_map_assoc φ h t.1.2 _ t.2.2,
    projectBase, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change HomogeneousLocalization.Away.map φ (↑t.snd)
    (HomogeneousLocalization.fromZeroRingHom (pieces a) _ (zeroMap a c)) =
    HomogeneousLocalization.fromZeroRingHom (pieces (tail a)) _ (zeroMap (tail a) c)
  have hc : φ ↑(zeroMap a c) = ↑(zeroMap (tail a) c) := by
    change coneCut a (Ideal.Quotient.mk (equationIdeal a) (C c)) = _
    rw [coneCut_mk,drop_C]
    rfl
  ext
  simp [HomogeneousLocalization.fromZeroRingHom,HomogeneousLocalization.Away.map,
    HomogeneousLocalization.map_mk,hc]

theorem insertZero_range (p : projective a) :
    p ∈ Set.range (insertZero a) ↔ p ∉ firstOpen a := by
  constructor
  · rintro ⟨x,rfl⟩ h
    apply h
    change coneCut a (lin a firstForm) ∈ x.asHomogeneousIdeal.toIdeal
    rw [coneCut_zero]
    exact Ideal.zero_mem _
  · intro h
    let I := p.asHomogeneousIdeal
    have hk : RingHom.ker (coneCut a) ≤ I.toIdeal := by
      rw [coneCut_kernel,Ideal.span_le,Set.singleton_subset_iff]
      exact not_not.mp h
    let J := I.map (coneCut a)
    have he : J.comap (coneCut a) = I := by
      apply HomogeneousIdeal.ext
      exact (Ideal.comap_map_of_surjective' _ (coneCut_onto a) _).trans (sup_eq_left.mpr hk)
    have hp : J.toIdeal.IsPrime := Ideal.map_isPrime_of_surjective (coneCut_onto a) hk
    have hn : ¬ HomogeneousIdeal.irrelevant (pieces (tail a)) ≤ J := by
      intro hi
      apply p.not_irrelevant_le
      change HomogeneousIdeal.irrelevant (pieces a) ≤ I
      rw [← he]
      apply (HomogeneousIdeal.irrelevant_le _).mpr
      intro i hi' z hz
      exact hi (HomogeneousIdeal.mem_irrelevant_of_mem _ hi' ((coneCut a).map_mem hz))
    exact ⟨⟨J,hp,hn⟩, ProjectiveSpectrum.ext he⟩

variable {E : Type} [Field E] (g : Spec (.of E) ⟶ Spec (.of F))
open CategoryTheory.Limits

def extendedCut : pullback g (projectBase (tail a)) ⟶ pullback g (projectBase a) :=
  pullback.map _ _ _ _ (𝟙 _) (insertZero a) (𝟙 _)
    (by simp) (by rw [Category.comp_id,insertZero_base])

instance extendedCut_closed : IsClosedImmersion (extendedCut a g) := by
  have pb : IsPullback (pullback.snd g (projectBase (tail a))) (extendedCut a g)
      (insertZero a) (pullback.snd g (projectBase a)) := by
    refine IsPullback.of_bot ?_ (by unfold extendedCut pullback.map; rw [pullback.lift_snd])
      (IsPullback.of_hasPullback g (projectBase a)).flip
    rw [insertZero_base,extendedCut,pullback.map,pullback.lift_fst,Category.comp_id]
    exact (IsPullback.of_hasPullback g (projectBase (tail a))).flip
  exact MorphismProperty.of_isPullback pb (insertZero_closed a)

theorem extendedCut_range (p : ↥(pullback g (projectBase a))) :
    p ∈ Set.range (extendedCut a g) ↔ pullback.snd g (projectBase a) p ∉ firstOpen a := by
  unfold extendedCut
  rw [Scheme.Pullback.range_map,Set.mem_inter_iff,Set.mem_preimage,Set.mem_preimage,
    insertZero_range]
  exact and_iff_right ⟨_,rfl⟩

#print axioms extendedCut_range
#print axioms extendedCut_closed

#print axioms insertZero_closed
#print axioms coneCut_kernel
end Kap15.H4Coordinates.Cuts
end
