import H4StereoTangent
import H4StereoOpen
import H4PointBasis
import H4AnisoEight
import H4SeedAffine
import H4CutSubgroups

/-!
# 有理点を持つ二次超曲面の指定切断による整係数生成

座標を変えるのはアフィン部分だけである。境界の計算を変えずに
最後に元の X₀ = X₁ = 0 を生成元として得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Kap15.H4Coordinates.Cuts.Pencil
open QuadricCycle.Chart H4.Generic.Cycles H4.Generic.Cycles.Product
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {F E : Type} [Field F] [Field E] [CharZero F] {n : ℕ}

namespace Stereo

private theorem factorial_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : IsDomain B ∧ UniqueFactorizationMonoid B) :
    IsDomain A ∧ UniqueFactorizationMonoid A := by
  obtain ⟨hd,hf⟩ := h
  exact ⟨e.injective.isDomain e,e.symm.toMulEquiv.uniqueFactorizationMonoid hf⟩

theorem sphere_zero (r : F) (b : Fin (n+5) → F) (hr : r ≠ 0) (hb : ∀ i, b i ≠ 0) :
    AffineTwoZero (Spec (.of (Sphere r b))) := by
  have ha : ∀ i, coeff r b i ≠ 0 := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [coeff] using hr
    | succ i => simpa [coeff] using hb i
  have := (factorial (-r) (coeff r b) ha).1
  refine affineZero_localization F (Submonoid.powers (t r b)) (B := U r b) ?_ ?_
  · rintro x hx _ ⟨m,rfl⟩ hmem
    obtain ⟨hd,hf⟩ := factorial_equiv (A := Sphere r b ⧸ tangent r b) (B := Model 0 b)
      (tangentEquiv r b).toRingEquiv (factorial 0 b hb)
    exact prime_zero_of_factorial_quotient (t r b) (t_ne_zero r b) x hx
      (x.isPrime.mem_of_pow_mem m hmem)
  · apply affineTwo_of_equiv (stereoEquiv r b hr).toRingEquiv
    exact Low.positiveZero_localization (Submonoid.powers (quad r b)) (V r b) 2 (by decide)

end Stereo

theorem represented_zero (c : F) (hc : c ≠ 0) (b : Fin (n+6) → F) (hb : Aniso b)
    (w : Fin (n+6) → F) (hw : Diag b w = -c) :
    AffineTwoZero (Spec (.of (Model c b))) := by
  obtain ⟨d,hd,⟨e⟩⟩ := point_basis b hb (-c) (neg_ne_zero.mpr hc) w hw
  apply affineTwo_of_equiv (modelOfIsometry c e).toRingEquiv
  have h := Stereo.sphere_zero (-c) d (neg_ne_zero.mpr hc) hd
  unfold Stereo.Sphere at h
  rw [neg_neg] at h
  exact h

theorem affine_of_isotropic (a : Fin (n+8) → F) (ha : ∀ i, a i ≠ 0) (hi : ¬ Aniso a) :
    AffineTwoZero (firstAffine a) := by
  apply affineTwo_of_equiv (chartEquiv a).toRingEquiv
  by_cases h : Aniso (tail a)
  · unfold Aniso at hi
    push Not at hi
    obtain ⟨x,hx,hn⟩ := hi
    rw [Fin.sum_univ_succ] at hx
    have hx0 : x 0 ≠ 0 := by
      intro e
      rw [e,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hx
      have he := h (x ∘ Fin.succ) hx
      exact hn (funext (fun i => Fin.cases e (fun j => congrFun he j) i))
    refine represented_zero (a 0) (ha 0) (tail a) h (fun i => x i.succ / x 0) ?_
    simp only [Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul,← pow_two,
      div_pow,← mul_div_assoc,← Finset.sum_div,tail,Function.comp_apply]
    apply (div_eq_iff (pow_ne_zero 2 hx0)).mpr
    linear_combination hx
  · exact isotropic_zero _ _ (fun i => ha i.succ) h

/-- Only the extended quadric needs to have a rational point. -/
theorem sections_of_isotropic (a : Fin (n+8) → F) (g : Spec (.of E) ⟶ Spec (.of F))
    (ha : ∀ i, a i ≠ 0) (hi : ¬ Aniso (extForm a g)) :
    Spans 1 (hyperplane a g ha) ∧ Spans 2 (doubleCut a g ha) := by
  let := (Spec.preimage g).hom.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  exact ⟨spans_one a g ha,(spans_two_iff a g ha).mpr
    (affine_of_isotropic _ (ext_ne a g ha) hi)⟩

theorem chow_two_of_isotropic (a : Fin (n+8) → F) (g : Spec (.of E) ⟶ Spec (.of F))
    (ha : ∀ i, a i ≠ 0) (hi : ¬ Aniso (extForm a g)) (m : ℤ) :
    degree (pullback g (projectBase a)) m 2 =
      AddSubgroup.zmultiples (prime m (doubleCut a g ha)) :=
  (sections_of_isotropic a g ha hi).2.degree_eq (by simpa using doubleCut_codim a ha g) m

#print axioms chow_two_of_isotropic
#print axioms Stereo.sphere_zero
#print axioms sections_of_isotropic
end Kap15.H4Coordinates.Cuts.Pencil
end
