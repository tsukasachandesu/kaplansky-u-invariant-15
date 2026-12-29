import CutLift

/-! Simultaneous motion of polynomial entries over the fraction field. -/
noncomputable section
namespace Kap15.Moving
open MvPolynomial QuadraticMap
open scoped TensorProduct Pointwise
variable {F A B σ τ ι κ : Type} [Field F] [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]

theorem entry_layer (x : σ → A) {p : MvPolynomial σ F} {d : ℕ} (hp : p.IsHomogeneous d) :
    aeval x p ∈ Dilation.layer F x d := by
  have hm : Submodule.map (aeval x).toLinearMap (homogeneousSubmodule σ F d) =
      Dilation.layer F x d := by
    rw [← homogeneousSubmodule_one_pow, Submodule.map_pow,
      homogeneousSubmodule_one_eq_span_X,Submodule.map_span,← Set.range_comp]
    simp [Function.comp_def,Dilation.layer]
  rw [← hm]
  exact ⟨p,hp,rfl⟩

def evalRows (x : σ → A) (g : κ → ι → MvPolynomial σ F) : κ → ι → A :=
  fun j i => aeval x (g j i)

theorem map_eval (f : A →ₐ[F] B) (x : σ → A) (p : MvPolynomial σ F) :
    f (aeval x p) = aeval (f ∘ x) p := MvPolynomial.comp_aeval_apply x f p

theorem evalRows_map (f : A →ₐ[F] B) (x : σ → A) (g : κ → ι → MvPolynomial σ F) :
    (fun j => onRows f (evalRows x g j)) = evalRows (f ∘ x) g := by
  ext j i
  exact map_eval f x (g j i)

variable (E : Type) [Field E] [Algebra F E] [Algebra (Params τ σ F) E]
    [IsScalarTower F (Params τ σ F) E]
    [Fintype σ] [DecidableEq σ]
    (a : σ → F) (u e : τ → σ → F) (l : List τ)

def free (F E τ σ : Type) [Field F] [Field E] [Algebra (Params τ σ F) E] (j : τ) (i : σ) : E :=
  algebraMap (Params τ σ F) E (X (j,i))

def shiftRows (g : κ → ι → MvPolynomial σ F) : κ → ι → MvPolynomial σ E :=
  fun j i => before a u e (free F E τ σ) l (g j i)

theorem shifted_entry (x : σ → A) (p : MvPolynomial σ F) :
    paramMap F E A τ σ (aeval (rotated a u e l x) p) =
      aeval (liftCoords F E x) (before a u e (free F E τ σ) l p) := by
  rw [before_aeval,map_eval,rotated,turn_map]
  have ht : (fun k => paramMap F E A τ σ ∘ knobs A k) =
      (fun k => algebraMap E (E ⊗[F] A) ∘ free F E τ σ k) := by
    funext k i
    exact paramMap_X (k,i)
  have hx : paramMap F E A τ σ ∘ (C ∘ x) = liftCoords F E x :=
    funext fun i => paramMap_C (x i)
  rw [ht,hx]

variable {a u e l}
    [Fintype τ] [DecidableEq τ] [Fintype ι] [Fintype κ] [IsFractionRing (Params τ σ F) E]

set_option maxHeartbeats 1000000 in
theorem general_regular (hu : ∀ i, diagonal a F (u i) = 0)
    (he : ∀ i, polar (diagonal a F) (u i) (e i) = 1)
    (hf : FullAxes a u) (hl : l.Nodup) (ha : ∀ i, i ∈ l)
    {x : σ → A} (hx : diagonal a A x = 0) {h : A}
    (hh : Function.Injective (fun z : A => h*z))
    {d : κ → ℕ} (g : κ → ι → MvPolynomial σ F) (hg : ∀ j i, (g j i).IsHomogeneous (d j)) :
    RegularOffOrigin (liftCoords F E x) (injR F E A h)
      (evalRows (liftCoords F E x) (shiftRows E a u e l g)) := by
  letI := (paramMap F E A τ σ).toRingHom.toAlgebra
  haveI : IsLocalization (denominators τ σ F A) (E ⊗[F] A) := param_local
  have hc := generic_cut (B := E ⊗[F] A) hu he hf hl ha hx
    (split_of_injective (K := F) hh) g hg
  change RegularOffOrigin (paramMap F E A τ σ ∘ fun i => C (x i))
    (paramMap F E A τ σ (C h)) (fun j i =>
      paramMap F E A τ σ (aeval (rotated a u e l x) (g j i))) at hc
  have hfix : (paramMap F E A τ σ ∘ fun i => C (x i)) = liftCoords F E x :=
    funext fun i => paramMap_C (x i)
  rw [hfix,paramMap_C] at hc
  simp only [shifted_entry] at hc
  exact hc

#print axioms general_regular
end Kap15.Moving
end

