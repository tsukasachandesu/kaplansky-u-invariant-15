import Mathlib

/-! Existence of a specialization on each finite system of coefficients. -/
namespace Kap15

def Specializes (F K E : Type) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] : Prop :=
  ∀ s : Set K, s.Finite → ∃ A : Subalgebra F K, s ⊆ A ∧ Nonempty (A →ₐ[F] E)

namespace Specializes

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H3.R1.H2.R1.H2.R1.lean#L918-L981 (via LTS Wiki)
-- Credit: @bigdegenenergy
private lemma exists_specialization.{u, v} {K : Type u} {J : Type v} {I : Type*} [Field K] [Infinite K] [Fintype I]
    (x : I → FractionRing (MvPolynomial J K)) :
    let R := MvPolynomial J K
    let E := FractionRing R
    ∃ (A : Type (max u v)) (_ : CommRing A) (_ : Algebra K A)
      (j : A →ₐ[K] E) (ev : A →ₐ[K] K) (y : I → A),
      Function.Injective j ∧ (∀ i, j (y i) = x i) ∧ (∀ i, x i ≠ 0 → ev (y i) ≠ 0) := by
  classical
  let R := MvPolynomial J K
  let E := FractionRing R
  let S := nonZeroDivisors R
  let d := IsLocalization.commonDenom S Finset.univ x
  let n (i : I) := IsLocalization.integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hn (i : I) : algebraMap R E (n i) = algebraMap R E (d : R) * x i := by
    simpa only [n, d, S, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hd : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.property
  have hnz (i : I) (hi : x i ≠ 0) : n i ≠ 0 := by
    intro h
    have he := hn i
    rw [h, map_zero] at he
    exact (mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd) hi) he.symm
  let s := Finset.univ.filter fun i => x i ≠ 0
  let p := (d : R) * ∏ i ∈ s, n i
  have hp : p ≠ 0 := mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr fun i hi =>
    hnz i (Finset.mem_filter.mp hi).2)
  obtain ⟨v, hv⟩ : ∃ v : J → K, MvPolynomial.eval v p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun u => by rw [map_zero]; exact h u)
  let g : R →ₐ[K] E := IsScalarTower.toAlgHom K R E
  let eval : R →ₐ[K] K := MvPolynomial.aeval v
  have hev_p : eval p ≠ 0 := hv
  have hev_d : eval (d : R) ≠ 0 := fun h => hev_p (by simp [p, h])
  have hev_n (i : I) (hi : x i ≠ 0) : eval (n i) ≠ 0 := fun h => by
    apply hev_p
    rw [show p = (d : R) * ∏ j ∈ s, n j from rfl, map_mul, map_prod]
    exact mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h))
  let A := Localization.Away (d : R)
  let j : A →ₐ[K] E := IsLocalization.Away.liftAlgHom _ (f := g)
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd))
  let ev : A →ₐ[K] K := IsLocalization.Away.liftAlgHom _ (f := eval)
    (isUnit_iff_ne_zero.mpr hev_d)
  let u : Submonoid.powers (d : R) := ⟨d, ⟨1, pow_one _⟩⟩
  let y (i : I) : A := IsLocalization.mk' A (n i) u
  have hmul (i : I) : algebraMap R A (d : R) * y i = algebraMap R A (n i) := by
    change algebraMap R A (u : R) * IsLocalization.mk' A (n i) u = _
    exact IsLocalization.mk'_spec' A _ _
  have hje (q : R) : j (algebraMap R A q) = algebraMap R E q := by simp [j, g]
  have hee (q : R) : ev (algebraMap R A q) = eval q := by simp [ev]
  refine ⟨A, inferInstance, inferInstance, j, ev, y, ?_, ?_, ?_⟩
  · apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (d : R)) j.toRingHom).mpr
    intro q1 q2
    change _ ↔ j (algebraMap R A q1) = j (algebraMap R A q2)
    rw [hje, hje]
    exact ⟨fun h => by simpa only [hje] using congrArg j h,
      fun h => congrArg (algebraMap R A) (IsFractionRing.injective R E h)⟩
  · intro i
    have h := congrArg j (hmul i)
    rw [map_mul, hje, hje, hn] at h
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd) h
  · intro i hi h
    have h' := congrArg ev (hmul i)
    rw [map_mul, hee, hee, h, mul_zero] at h'
    exact hev_n i hi h'.symm

private theorem restrict_place {F K E T A : Type} [Field F] [Field K] [Field E] [Field T]
    [Algebra F K] [Algebra F E] [Algebra F T] [Algebra E T]
    (he : ∀ c : F, algebraMap F T c = algebraMap E T (algebraMap F E c))
    [CommRing A] [Algebra E A] (s : Set K) (i : K →ₐ[F] T) (j : A →ₐ[E] T) (e : A →ₐ[E] E)
    (y : s → A) (hj : Function.Injective j) (hy : ∀ z, j (y z) = i z) :
    ∃ B : Subalgebra F K, s ⊆ B ∧ Nonempty (B →ₐ[F] E) := by
  let : IsScalarTower F E T := IsScalarTower.of_algebraMap_eq he
  let : Algebra F A := ((algebraMap E A).comp (algebraMap F E)).toAlgebra
  let : IsScalarTower F E A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j' := j.restrictScalars F
  let B := j'.range.comap i
  let g : B →ₐ[F] j'.range := (i.comp B.val).codRestrict j'.range (fun x => x.property)
  let u := AlgEquiv.ofInjective j' hj
  refine ⟨B,?_,⟨(e.restrictScalars F).comp (u.symm.toAlgHom.comp g)⟩⟩
  intro z hz
  exact ⟨y ⟨z,hz⟩,hy ⟨z,hz⟩⟩

theorem rational {F K E J : Type} [Field F] [Field K] [Field E] [Infinite E]
    [Algebra F K] [Algebra F E]
    [Algebra F (FractionRing (MvPolynomial J E))]
    (he : ∀ c : F, algebraMap F (FractionRing (MvPolynomial J E)) c =
      algebraMap E (FractionRing (MvPolynomial J E)) (algebraMap F E c))
    (i : K →ₐ[F] FractionRing (MvPolynomial J E)) : Specializes F K E := by
  intro s hs
  classical
  let := hs.fintype
  obtain ⟨A,_,_,j,e,y,hj,hy,_⟩ :=
    exists_specialization (K := E) (J := J) (fun x : s => i x)
  exact restrict_place he s i j e y hj hy

end Specializes
end Kap15
