import AlgebraQuotient
import WeakQuotient

/-! Hilbert congruences on arbitrary commutative algebras, including
algebras with zero divisors. -/
namespace Kap15.Hilbert
open Module Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F : Type} [Field F] {k m : ℕ} {a : Fin m → F}

theorem algebra_models (R : Type) [CommRing R] [Algebra F R] (x : Fin m → R)
    (hx : (∑ i, algebraMap F R (a i) * x i ^ 2) = 0) (U : Submodule F R) (hu : U.FG) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra F T) (z : Fin m → T)
      (B : Submodule F T) (Z : ℕ → Submodule F T), B.FG ∧
      Coherent (space F z) Z ∧ (∀ n, Z n ≤ space F z ^ n * B) ∧
      (∀ n u, u ∈ space F z ^ n * B →
        (∑ i, algebraMap F T (a i) * z i ^ 2) * u ∈ Z (n+2)) ∧
      (fun i => dim (space F z ^ i * B) - dim (Z i)) =
        (fun i => (Module.finrank F ↥((span F (Set.range x)) ^ i * U) : ℤ)) := by
  let P := MvPolynomial R F
  let T := FractionRing P
  let j := IsScalarTower.toAlgHom F P T
  have hj : Function.Injective j := IsFractionRing.injective P T
  let g : P →ₐ[F] R := MvPolynomial.aeval (id : R → R)
  let t : R → P := MvPolynomial.X
  have gt (u : R) : g (t u) = u := MvPolynomial.aeval_X _ _
  obtain ⟨s,hs,hs'⟩ := fg_def.mp hu
  let W := span F (t '' s)
  have hw : W.FG := fg_span (hs.image t)
  have he : W.map g.toLinearMap = U := by
    unfold W
    rw [map_span,Set.image_image,show (fun u => g.toLinearMap (t u)) = id from funext gt,
      Set.image_id]
    exact hs'
  let w := t ∘ x
  have hx' : (∑ i, algebraMap F R (a i) * g (w i) ^ 2) = 0 := by
    simpa only [w,Function.comp_apply,gt] using hx
  obtain ⟨Z,hz,hle,hq,hr⟩ := quotient_model j hj g w hx' hw
  refine ⟨T,inferInstance,inferInstance,fun i => j (w i),_,Z,hw.map j.toLinearMap,
    hz,hle,hq,?_⟩
  have hg : (fun i => g (w i)) = x := funext fun i => gt _
  rw [he,hg] at hr
  exact funext hr

theorem WeakParity.algebra (h : WeakParity k a)
    (R : Type) [CommRing R] [Algebra F R] (x : Fin m → R)
    (hx : (∑ i, algebraMap F R (a i) * x i ^ 2) = 0)
    (U : Submodule F R) (hu : U.FG)
    (hd : TailDeg (k+1) (fun i => (Module.finrank F ↥((span F (Set.range x)) ^ i * U) : ℤ))) :
    WeakSection k (fun i => (Module.finrank F ↥((span F (Set.range x)) ^ i * U) : ℤ)) := by
  obtain ⟨T,_,_,z,B,Z,hb,hz,hle,hq,he⟩ := algebra_models R x hx U hu
  rw [←he] at hd ⊢
  exact weak_quotient h hb hz hle hq hd

theorem GrowthParity.algebra (h : GrowthParity k a)
    (R : Type) [CommRing R] [Algebra F R] (x : Fin m → R)
    (hx : (∑ i, algebraMap F R (a i) * x i ^ 2) = 0)
    (U : Submodule F R) (hu : U.FG)
    (hd : TailDeg (k+1) (fun i => (Module.finrank F ↥((span F (Set.range x)) ^ i * U) : ℤ))) :
    EvenSection k (fun i => (Module.finrank F ↥((span F (Set.range x)) ^ i * U) : ℤ)) := by
  obtain ⟨T,_,_,z,B,Z,hb,hz,hle,hq,he⟩ := algebra_models R x hx U hu
  rw [←he] at hd ⊢
  exact parity_quotient h hb hz hle hq hd

#print axioms WeakParity.algebra
end Kap15.Hilbert
