import MotionBlock
import MotionNak

/-! The axes of the successive affine charts still span after making a
general change of coordinates. We need just one denominator. -/
noncomputable section
namespace Kap15.Moving
open MvPolynomial QuadraticMap
variable {F A B σ τ : Type} [CommRing F] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B]
    [Fintype σ] [DecidableEq σ]
    (a : σ → F) (u e : τ → σ → F) (k : τ) (l : List τ)

def axis (t : τ → σ → A) : (σ → A) →ₗ[A] A :=
  ((diagonal a A).polarBilin (algebraMap F A ∘ u k)).comp (turnHom a u e t l)

theorem axis_eq (t : τ → σ → A) (x : σ → A) :
    axis a u e k l t x = coord a (u k) (turn a u e t l x) := rfl

theorem axis_map (j : A →ₐ[F] B) (t : τ → σ → A) (x : σ → A) :
    j (axis a u e k l t x) = axis a u e k l (fun i => j ∘ t i) (j ∘ x) := by
  have he : j ∘ (algebraMap F A ∘ u k) = algebraMap F B ∘ u k :=
    funext fun i => j.commutes _
  rw [axis_eq,axis_eq,coord,coord,polar_map,turn_map,he]

def entry (j : σ) : Params τ σ F := axis a u e k l (knobs F) (Pi.single j 1)

def origin (τ σ F : Type) [CommRing F] : Params τ σ F →ₐ[F] F :=
  aeval (R := F) (0 : τ × σ → F)

theorem single_map {P D : Type} [CommRing P] [CommRing D] [Algebra F P] [Algebra F D]
    (f : P →ₐ[F] D) (j : σ) :
    f ∘ (Pi.single j 1 : σ → P) = Pi.single j 1 := by
  funext i
  by_cases h : i = j <;> simp [Pi.single_apply,h]

theorem entry_at_zero (j : σ) :
    origin τ σ F (entry a u e k l j) = polar (diagonal a F) (u k) (Pi.single j 1) := by
  have ht : (fun i => origin τ σ F ∘ (knobs F i : σ → Params τ σ F)) = 0 := by
    funext i m
    simp [knobs,origin]
  rw [entry,axis_map,single_map,ht,axis_eq,turn_zero,coord]
  simp

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem axis_expand (x : σ → A) :
    coord a (u k) (rotated a u e l x) =
      ∑ j, entry a u e k l j • (C (x j) : Params τ σ A) := by
  let f := MvPolynomial.mapAlgHom (σ := τ × σ) (Algebra.ofId F A)
  let g := axis a u e k l (knobs A)
  have ht : (fun i => f ∘ (knobs F i : σ → Params τ σ F)) = knobs A := by
    funext i m
    simp [knobs,f]
  have he (j : σ) : algebraMap (Params τ σ F) (Params τ σ A) (entry a u e k l j) =
      g (Pi.single j 1) := by
    change f (axis a u e k l (knobs F) (Pi.single j 1)) = _
    rw [axis_map,single_map,ht]
  have hx : (∑ j, (C (x j) : Params τ σ A) • (Pi.single j 1 : σ → Params τ σ A)) = C ∘ x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change g (C ∘ x) = _
  rw [←hx,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,smul_eq_mul,Algebra.smul_def,he,mul_comm]

variable [Fintype τ]
def FullAxes : Prop :=
  ∀ i, ∃ s : τ → F, ∀ j, ∑ k, s k * polar (diagonal a F) (u k) (Pi.single j 1) =
      if j = i then 1 else 0

theorem patch_axes (hs : FullAxes a u) (x : σ → A) (ends : τ → List τ)
    (B : Ideal (Params τ σ A))
    (hb : ∀ j, coord a (u j) (rotated a u e (ends j) x) ∈ B) :
    ∃ r : Params τ σ F, origin τ σ F r = 1 ∧ ∀ j, r • (C (x j) : Params τ σ A) ∈ B := by
  refine patch_linear (origin τ σ F) (fun j => entry a u e j (ends j))
    (fun i => C (x i) : σ → Params τ σ A) (B.restrictScalars (Params τ σ F)) ?_ ?_
  · intro j
    rw [← axis_expand]
    exact hb j
  · simpa only [entry_at_zero,FullAxes] using hs

#print axioms patch_axes
end Kap15.Moving
end

