import H4SliceFactor
import H4CutFiber
import H4LowPrimes

/-! The first hyperplane in the quadric. Its homogeneous ideal is prime,
and its generic point lies on the last standard open. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Pointwise
namespace Kap15.H4Coordinates.Cuts
open QuadricCycle.Chart MvPolynomial
set_option maxHeartbeats 470000

variable {F E : Type} [Field F] [Field E] {m : ℕ} (a : Fin (m+5) → F)
def firstForm : Fin (m+5) → F := Pi.single 0 1
abbrev firstOpen := Proj.basicOpen (pieces a) (lin a firstForm)

theorem firstSlice : slice (firstForm (F := F) (m := m)) = X 0 := by
  simp [slice,firstForm,Pi.single_apply]

theorem first_lin [CharZero F] (ha : ∀ i, a i ≠ 0) : lin a firstForm ≠ 0 := by
  intro h
  apply first_ne a ha
  have e := congrArg (QuadricCycle.Chart.restrict a lastForm) h
  rw [map_zero,lin,firstSlice] at e
  exact e

private theorem linear_irred {B ι : Type} [CommRing B] [IsDomain B] [Algebra F B]
    {z : ι → B} (D : Moving.Dilation F z) (i : ι)
    (hn : z i ≠ 0) (hu : ¬ IsUnit (z i)) : Irreducible (z i) := by
  have h : z i ∈ Moving.Dilation.layer F z 1 := by
    rw [Moving.Dilation.layer,pow_one]
    exact Submodule.subset_span ⟨i,rfl⟩
  have unit {b : B} (h0 : b ≠ 0) (hb : b ∈ Moving.Dilation.layer F z 0) : IsUnit b := by
    rw [Moving.Dilation.layer,pow_zero,Submodule.mem_one] at hb
    obtain ⟨t,rfl⟩ := hb
    exact (show t ≠ 0 from fun ht => h0 (by rw [ht,map_zero])).isUnit.map _
  refine ⟨hu,fun b c e => ?_⟩
  rw [e] at h hn
  obtain ⟨u,v,h1,hb,hc⟩ := D.factor hn h
  rcases (show u = 0 ∨ v = 0 by omega) with rfl | rfl
  · exact Or.inl (unit (left_ne_zero_of_mul hn) hb)
  · exact Or.inr (unit (right_ne_zero_of_mul hn) hc)

variable [CharZero F]

theorem first_prime (ha : ∀ i, a i ≠ 0) : Prime (lin a firstForm) := by
  have := chart_field a ha
  have := coneDomain a ha
  have := cone_factorial a ha
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  have hn := first_lin a ha
  have hu : ¬ IsUnit (lin a firstForm) := by
    have := domain (b := tail a) (fun i => ha i.succ)
    intro h
    have hh := (h.map (QuadricCycle.Chart.restrict a lastForm)).map (cut a)
    rw [lin,firstSlice] at hh
    change IsUnit (cut a (x a 0)) at hh
    rw [cut_zero] at hh
    exact not_isUnit_zero hh
  revert hn hu
  unfold lin QuadricCycle.Chart.Cone equationIdeal
  have he : eqn a = Moving.Cone.quad a := by
    simp only [eqn,Moving.Cone.quad,Moving.diagonal,QuadraticMap.weightedSumSquares_apply,
      smul_eq_mul,MvPolynomial.algebraMap_eq,pow_two]
  rw [firstSlice]
  let P := fun p : MvPolynomial (Fin (m+5)) F =>
    let x := Ideal.Quotient.mk (Ideal.span {p}) (X (0 : Fin (m+5)))
    x ≠ 0 → ¬ IsUnit x → Irreducible x
  change P (eqn a)
  rw [he]
  have := (Moving.Cone.root_universal a).domain (Moving.Cone.rootD a)
    (by rw [Fintype.card_fin]; omega) ha
  exact linear_irred (Moving.Cone.rootD a) 0

theorem first_boundary (ha : ∀ i, a i ≠ 0) :
    ∃ t : projective a, t ∈ standardOpen a ∧ t ∉ firstOpen a ∧
      ∀ y : projective a, y ∉ firstOpen a → t ⤳ y := by
  have := domain (b := tail a) (fun i => ha i.succ)
  let I : Ideal (QuadricCycle.Chart.Cone a) := Ideal.span {lin a firstForm}
  have hI : I.IsHomogeneous (pieces a) := by
    apply Ideal.homogeneous_span
    rintro z (rfl : z = lin a firstForm)
    exact ⟨1,lin_one _ _⟩
  have hp : I.IsPrime := (Ideal.span_singleton_prime (first_lin a ha)).mpr (first_prime a ha)
  have hn : lin a lastForm ∉ I := by
    intro h
    let f := (cut a).toRingHom.comp (QuadricCycle.Chart.restrict a lastForm)
    have hi : I ≤ RingHom.ker f := by
      rw [show I = Ideal.span {lin a firstForm} from rfl,Ideal.span_le,Set.singleton_subset_iff,
        lin,firstSlice]
      exact cut_zero a
    have he : f (lin a lastForm) = 0 := hi h
    rw [show f (lin a lastForm) = cut a (QuadricCycle.Chart.restrict a lastForm (lin a lastForm))
      from rfl,restrict_lin,map_one] at he
    exact one_ne_zero he
  let t : ProjectiveSpectrum (pieces a) :=
    ⟨⟨I,hI⟩,hp,fun h => hn (h (HomogeneousIdeal.mem_irrelevant_of_mem (pieces a)
      Nat.zero_lt_one (lin_one a lastForm)))⟩
  refine ⟨t,hn,fun h => h (Ideal.mem_span_singleton_self _),fun y hy => ?_⟩
  apply specializes_iff_mem_closure.mpr
  apply (ProjectiveSpectrum.le_iff_mem_closure (pieces a) t y).mp
  change I ≤ y.asHomogeneousIdeal.toIdeal
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (not_not.mp hy))

theorem first_nonempty (ha : ∀ i, a i ≠ 0) : Nonempty (firstOpen a) := by
  have := chart_field a ha
  have := coneDomain a ha
  have hx := first_lin a ha
  let t : ProjectiveSpectrum (pieces a) :=
    ⟨⊥,show (⊥ : Ideal (QuadricCycle.Chart.Cone a)).IsPrime from Ideal.isPrime_bot,
      fun h => hx (h (HomogeneousIdeal.mem_irrelevant_of_mem (pieces a)
        Nat.zero_lt_one (lin_one a firstForm)))⟩
  exact ⟨⟨t,hx⟩⟩

/-- A prime divisor over X₀ = 0 must lie in the last chart. Flatness
lifts the chain of generalizations from the original quadric. -/
theorem boundary_in_last (ha : ∀ i, a i ≠ 0) {T : Scheme.{0}} [IsIntegral T]
    (f : T ⟶ projective a) [Flat f]
    (y : T) (hy : Order.coheight y = 1) (h : f y ∉ firstOpen a) :
    f y ∈ standardOpen a := by
  have := chart_field a ha
  have := (projective_integral_open a ha).1
  obtain ⟨t,ht,nt,gen⟩ := first_boundary a ha
  obtain ⟨z,hz,hf⟩ := Flat.generalizingMap f (gen (f y) h)
  have htop : f (genericPoint T) ∈ firstOpen a := by
    obtain ⟨v,hv⟩ := first_nonempty a ha
    obtain ⟨w,_,hw⟩ := Flat.generalizingMap f (genericPoint_specializes (f y))
    have hg : f w ∈ firstOpen a := hw.symm ▸
      (genericPoint_specializes v).mem_open (firstOpen a).isOpen hv
    exact ((genericPoint_specializes w).map f.continuous).mem_open (firstOpen a).isOpen hg
  by_cases e : y = z
  · rwa [e,hf]
  have hlt : y < z := ⟨hz,fun r => e (Specializes.antisymm r hz).eq⟩
  have ne : z ≠ genericPoint T := by
    rintro rfl
    exact nt (hf ▸ htop)
  have hle := Order.coheight_add_one_le hlt
  have hlo := Order.coheight_add_one_le (H4.Generic.Cycles.Low.strict_generic ne)
  rw [H4.Generic.Cycles.Product.Curve.generic_height,zero_add] at hlo
  rw [hy] at hle
  have e' := (add_le_add_left hlo 1).trans hle
  norm_num at e'

omit [CharZero F] in
theorem coord_on_last (i : Fin (m+5)) (p : Spec (.of (R a))) :
    into_projective a lastForm p ∈ Proj.basicOpen (pieces a) (lin a (Pi.single i 1)) ↔ x a i ∉ p.asIdeal := by
  have h : into_projective a lastForm ⁻¹ᵁ Proj.basicOpen (pieces a) (lin a (Pi.single i 1)) = PrimeSpectrum.basicOpen (x a i) := by
    unfold into_projective
    rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.zero_lt_one
        (lin_one a (Pi.single i 1))]
    change (Spec (.of (R a))).basicOpen ((Scheme.ΓSpecIso (.of (R a))).inv
      (QuadricCycle.Chart.restrict a lastForm (lin a (Pi.single i 1)))) = _
    rw [basicOpen_eq_of_affine,lin,show slice (F := F) (Pi.single i 1) = X i by simp [slice,Pi.single_apply]]
    rfl
  change p ∈ into_projective a lastForm ⁻¹ᵁ Proj.basicOpen (pieces a) (lin a (Pi.single i 1)) ↔ _
  rw [h]
  rfl

omit [CharZero F] in
theorem first_on_last (p : Spec (.of (R a))) :
    into_projective a lastForm p ∈ firstOpen a ↔ x a 0 ∉ p.asIdeal :=
  coord_on_last a 0 p

open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false in
omit [CharZero F] in
def firstBaseChange (E : Type) [Field E] [Algebra F E] :
    E ⊗[F] RingOf a firstForm ≃ₐ[E] RingOf (algebraMap F E ∘ a) firstForm := by
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := F) E _ E (defining a firstForm)).trans
    (Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv F E) ?_)
  simp only [defining,firstSlice,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  simp [eqn,algebraTensorAlgEquiv_tmul]

theorem first_tensor (ha : ∀ i, a i ≠ 0) (E : Type) [Field E] [Algebra F E] :
    IsDomain (E ⊗[F] RingOf a firstForm) ∧
    UniqueFactorizationMonoid (E ⊗[F] RingOf a firstForm) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have h : ∀ i, (algebraMap F E ∘ a) i ≠ 0 := fun i => (map_ne_zero _).mpr (ha i)
  obtain ⟨hd,hf⟩ := linear_slice _ h _ (first_lin _ h)
  let e := firstBaseChange a E
  have := e.injective.isDomain e
  exact ⟨this,e.toRingEquiv.symm.toMulEquiv.uniqueFactorizationMonoid hf⟩

#print axioms first_tensor
#print axioms boundary_in_last
#print axioms first_boundary
end Kap15.H4Coordinates.Cuts
end
