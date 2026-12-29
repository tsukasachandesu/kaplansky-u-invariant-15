import H4Moving
import H4LowPrimes
import Mathlib.RingTheory.Ideal.UFD

/-! Moving a divisor into the complement of a factorial affine open.
We use the actual local colength definition of H4's principal cycles. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
namespace H4.Generic.Cycles.Low
open Product
variable {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
set_option maxHeartbeats 450000

omit [IsIntegral X] in
private theorem height_affine (hU : IsAffineOpen U) (y : U) :
    (hU.primeIdealOf y).asIdeal.height = Order.coheight y.val := by
  refine (idealHeight_eq_coheight Γ(X,U) (hU.primeIdealOf y)).trans ?_
  refine (coheight_eq_of_isOpenImmersion (x := hU.primeIdealOf y) hU.fromSpec).symm.trans ?_
  exact congrArg Order.coheight (hU.fromSpec_primeIdealOf y)

private theorem cover_one {y : X} (hy : Order.coheight y = 1) :
    y ⋖ genericPoint X := by
  have hn : y ≠ genericPoint X := by
    rintro rfl
    rw [Curve.generic_height] at hy
    exact zero_ne_one hy
  refine ⟨strict_generic hn,fun z h k => ?_⟩
  have a := Order.coheight_add_one_le h
  have b := Order.coheight_add_one_le k
  rw [hy] at a
  rw [Curve.generic_height,zero_add] at b
  have e := (add_le_add_left b 1).trans a
  norm_num at e

private theorem local_principal (hU : IsAffineOpen U) (y : U)
    (a : Γ(X,U)) (h : (hU.primeIdealOf y).asIdeal = Ideal.span {a}) :
    colength (genericPoint_specializes y.val) (X.presheaf.germ U y.val y.property a) = 1 := by
  let : Algebra Γ(X,U) (LocalRing y.val) := (X.presheaf.germ U y.val y.property).hom.toAlgebra
  have := hU.isLocalization_stalk y
  have e := IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf y).asIdeal
    (LocalRing y.val)
  rw [h,Ideal.map_span,Set.image_singleton] at e
  rw [colength,Moving.vanishing_generic,sup_of_le_right bot_le]
  change Order.coheight (Ideal.span {algebraMap Γ(X,U) (LocalRing y.val) a}) = _
  rw [e,Moving.maximal_colength]

omit [IsIntegral X] in
private theorem away_unit (hU : IsAffineOpen U) (y z : U)
    (hy : Order.coheight y.val = 1) (hz : Order.coheight z.val = 1)
    (hne : z.val ≠ y.val) (a : Γ(X,U))
    (h : (hU.primeIdealOf y).asIdeal = Ideal.span {a}) :
    IsUnit (X.presheaf.germ U z.val z.property a) := by
  let : Algebra Γ(X,U) (LocalRing z.val) := (X.presheaf.germ U z.val z.property).hom.toAlgebra
  have := hU.isLocalization_stalk z
  have hn : a ∉ (hU.primeIdealOf z).asIdeal := by
    intro mem
    have lt : (hU.primeIdealOf y).asIdeal < (hU.primeIdealOf z).asIdeal := by
      refine lt_of_le_of_ne ?_ fun eq => hne ?_
      · rw [h,Ideal.span_le]
        exact Set.singleton_subset_iff.mpr mem
      · exact (hU.fromSpec_primeIdealOf z).symm.trans
          ((congrArg hU.fromSpec (PrimeSpectrum.ext eq.symm)).trans (hU.fromSpec_primeIdealOf y))
    have e := Ideal.height_add_one_le_of_lt_of_isPrime lt
    rw [height_affine,height_affine,hy,hz] at e
    norm_num at e
  exact IsLocalization.map_units (LocalRing z.val)
    (⟨a,hn⟩ : (hU.primeIdealOf z).asIdeal.primeCompl)

/-- On U the principal divisor is exactly the prime with coefficient one.
The coefficients outside U are left free. -/
theorem prime_on_factorial_open [AlgebraicGeometry.IsNoetherian X] [Nonempty U]
    (hU : IsAffineOpen U) [UniqueFactorizationMonoid Γ(X,U)]
    (y : U) (hy : Order.coheight y.val = 1) :
    ∃ D : Cycle X, Principal D ∧ (∀ z, D z ≠ 0 → z ⋖ genericPoint X) ∧ D y.val = 1 ∧ ∀ z ∈ U, z ≠ y.val → D z = 0 := by
  have ht := (height_affine hU y).trans hy
  obtain ⟨a,ha⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one ht
  have hn : a ≠ 0 := by
    intro e
    apply (hU.primeIdealOf y).asIdeal.ne_bot_of_height_eq_one ht
    simpa [e] using ha
  let η := genericPoint X
  have hη := (genericPoint_specializes y.val).mem_open U.isOpen y.property
  let u := X.presheaf.germ U η hη a
  have hu : IsUnit u := by
    change IsUnit (X.germToFunctionField U a)
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (X.germToFunctionField_injective U)).mpr hn)
  obtain ⟨D,hd,ho⟩ := finiteDivisors_of_noetherian X η u hu
  refine ⟨D,⟨η,u,hu,hd,ho⟩,hd,?_,?_⟩
  · have hc := cover_one hy
    apply order_unique hc.1.le (ho y.val hc)
    refine ⟨X.presheaf.germ U y.val y.property a,1,1,0,?_,by simp,?_,?_,?_,by simp⟩
    · rw [germ_of_section]; exact hu
    · rw [germ_of_section,map_one,mul_one]
      exact sub_self u ▸ (Ideal.zero_mem _)
    · simpa using local_principal hU y a ha
    · simp [colength]
  · intro z hz he
    by_contra hnz
    have hc := hd z hnz
    have h1 : Order.coheight z = 1 := by
      simpa using Frames.codim_one_of_cover (X := X) hc
    have hm := away_unit hU y ⟨z,hz⟩ hy h1 he a ha
    have h0 := order_zero_of_unit hc.1.le _ hm
    rw [germ_of_section] at h0
    exact hnz (order_unique hc.1.le (ho z hc) h0)

/-- With a single prime divisor in the complement, that divisor generates CH¹. -/
theorem divisor_generation [AlgebraicGeometry.IsNoetherian X] [Nonempty U]
    (hU : IsAffineOpen U) [UniqueFactorizationMonoid Γ(X,U)]
    (d : X) (bound : ∀ z : X, Order.coheight z = 1 → z ∉ U → z = d)
    (y : X) (hy : Order.coheight y = 1) :
    ∃ n : ℤ, prime 0 y = n • prime 0 d := by
  classical
  by_cases he : y ∈ U
  · obtain ⟨D,hD,hd,h1,h0⟩ := prime_on_factorial_open hU ⟨y,he⟩ hy
    let c : Cycle X := Finsupp.single y 1 - D
    have hs : ∀ z, c z ≠ 0 → z = d := by
      intro z hn
      by_cases hz : z = y
      · subst z
        exact (hn (by simp [c,h1])).elim
      have hn' : D z ≠ 0 := fun e => hn (by simp [c,Finsupp.single_eq_of_ne hz,e])
      exact bound z (by simpa using Frames.codim_one_of_cover (X := X) (hd z hn'))
        (fun hm => hn' (h0 z hm hz))
    have eq : c = Finsupp.single d (c d) := by
      ext z
      by_cases h : z = d
      · simp [h]
      · rw [Finsupp.single_eq_of_ne h]
        exact not_ne_iff.mp (fun hn => h (hs z hn))
    refine ⟨c d,?_⟩
    have hc := congrArg (cl 0) eq
    rw [cl_single] at hc
    simpa only [c,map_sub,cl_principal 0 hD,sub_zero,prime] using hc
  · exact ⟨1,by rw [bound y hy he,one_zsmul]⟩

#print axioms prime_on_factorial_open
#print axioms divisor_generation
end H4.Generic.Cycles.Low
end
