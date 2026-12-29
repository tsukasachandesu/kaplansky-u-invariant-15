import CutGeneral
import CutUnion

/-! One family of motions works for all the cuts in a flag. -/
noncomputable section
namespace Kap15.Moving
open MvPolynomial QuadraticMap Submodule Filter
open scoped TensorProduct Pointwise
open Kap15.Hilbert.Graded
variable {F A B σ τ ι κ : Type} [Field F] [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {a : σ → F}

structure Sweep {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] (a : σ → F) (τ : Type)
    [Fintype τ] [DecidableEq τ] where
  u : τ → σ → F
  e : τ → σ → F
  null : ∀ i, diagonal a F (u i) = 0
  dual : ∀ i, polar (diagonal a F) (u i) (e i) = 1
  full : FullAxes a u

theorem sweep_exists [NeZero (2 : F)] {v : σ → F}
    (ha : ∀ i, a i ≠ 0) (hv : diagonal a F v = 0) (hn : v ≠ 0) :
    Nonempty (Sweep a (Option (Option σ))) := by
  obtain ⟨u,e,hu,he,hf⟩ := axes_exist ha hv hn
  exact ⟨⟨u,e,hu,he,hf⟩⟩

variable (E : Type) [Field E] [Algebra F E] [Algebra (Params τ σ F) E]
    [IsScalarTower F (Params τ σ F) E]
    (s : Sweep a τ) {x : σ → A} {d : κ → ℕ} {g : κ → ι → MvPolynomial σ F}

def Sweep.matrix (x : σ → A) (g : κ → ι → MvPolynomial σ F) : κ → ι → E ⊗[F] A :=
  evalRows (liftCoords F E x) (shiftRows E a s.u s.e Finset.univ.toList g)

def Sweep.sectionDim (x : σ → A) (g : κ → ι → MvPolynomial σ F) (m : ℕ) : ℤ :=
  dim (rows E (liftCoords F E x) (s.matrix E x g) m)

theorem Sweep.entries (x : σ → A) (hg : ∀ j i, (g j i).IsHomogeneous (d j)) :
    ∀ j i, s.matrix E x g j i ∈ Dilation.layer E (liftCoords F E x) (d j) :=
  fun j i => entry_layer _ (before_hom _ _ _ _ _ (hg j i))

theorem Sweep.restrict (x : σ → A) (g : κ → ι → MvPolynomial σ F) (f : A →ₐ[F] B) :
    (fun j => onRows (extendMap E f) (s.matrix E x g j)) = s.matrix E (f ∘ x) g := by
  unfold Sweep.matrix
  rw [evalRows_map]
  have h : extendMap E f ∘ liftCoords F E x = liftCoords F E (f ∘ x) :=
    funext fun i => extendMap_right E f (x i)
  rw [h]

theorem coord_mem (x : σ → A) (f : A →ₐ[F] B) (i : σ) :
    f (x i) ∈ span F (Set.range (f ∘ x)) :=
  subset_span (Set.mem_range_self (f := f ∘ x) i)

theorem lift_layer_one {h : A} (hh : h ∈ Dilation.layer F x 1) :
    injR F E A h ∈ Dilation.layer E (liftCoords F E x) 1 := by
  simp only [Dilation.layer,pow_one] at *
  exact lift_span E hh

variable [Fintype ι] [Fintype κ] [IsFractionRing (Params τ σ F) E]

theorem Sweep.regular (hx : diagonal a A x = 0) {h : A}
    (hh : Function.Injective (fun z : A => h*z))
    (hg : ∀ j i, (g j i).IsHomogeneous (d j)) :
    RegularOffOrigin (liftCoords F E x) (injR F E A h) (s.matrix E x g) :=
  general_regular E s.null s.dual s.full (Finset.nodup_toList _) (by simp) hx hh g hg

set_option maxHeartbeats 900000 in
theorem Sweep.difference (hx : diagonal a A x = 0)
    (D : Dilation F x) (f : A →ₐ[F] B) (D' : Dilation F (f ∘ x))
    (hf : Function.Surjective f) {h : A} (hh : h ∈ Dilation.layer F x 1)
    (hi : Function.Injective (fun z : A => h*z)) (he : ∀ z, f z = 0 ↔ h ∣ z)
    (hg : ∀ j i, (g j i).IsHomogeneous (d j)) :
    ∀ᶠ n : ℕ in atTop, s.sectionDim E x g (n+1) - s.sectionDim E x g n =
      s.sectionDim E (f ∘ x) g (n+1) := by
  letI := (D.extend E).noetherian
  have hc := cut_difference (D.extend E) (D'.extend E) (extendMap E f)
    (extendMap_surj E hf) (extendMap_span E (coord_mem x f)) (lift_layer_one E hh)
    (regular_tensor E hi) (extendMap_kernel E f he) (s.entries E x hg)
    (s.regular E hx hi hg)
  rw [s.restrict E x g f] at hc
  exact hc

variable {R : Type} [CommRing R] [Algebra F R]

set_option maxHeartbeats 1100000 in
theorem Sweep.union (hx : diagonal a A x = 0)
    (D : Dilation F x) (f : A →ₐ[F] B) (p : A →ₐ[F] R)
    (D' : Dilation F (f ∘ x)) (D'' : Dilation F (p ∘ x))
    (hf : Function.Surjective f) (hp : Function.Surjective p)
    {h k : A} (hh : h ∈ Dilation.layer F x 1) (hk : h * k = 0)
    (hi : Function.Injective (fun z : R => p h*z))
    (he : ∀ z, f z = 0 ↔ h ∣ z) (he' : ∀ z, p z = 0 ↔ k ∣ z)
    (hg : ∀ j i, (g j i).IsHomogeneous (d j)) :
    ∀ᶠ n : ℕ in atTop, s.sectionDim E x g (n+1) =
      s.sectionDim E (f ∘ x) g (n+1) + s.sectionDim E (p ∘ x) g n := by
  letI := (D''.extend E).noetherian
  have ha := extendMap_kernel E f he
  have hb := extendMap_kernel E p he'
  have hmul : Function.Injective (fun z : E ⊗[F] R =>
      extendMap E p (injR F E A h) * z) := by
    simp only [extendMap_right]
    exact regular_tensor E hi
  have hj (b) (u : extendMap E f b = 0) (v : extendMap E p b = 0) : b = 0 := by
    obtain ⟨c,rfl⟩ := (ha _).mp u
    rw [map_mul] at v
    obtain ⟨w,rfl⟩ := (hb _).mp (hmul (v.trans (mul_zero _).symm))
    rw [← mul_assoc,← map_mul,hk,map_zero,zero_mul]
  have hx' : diagonal a R (p ∘ x) = 0 := by rw [← diagonal_map, hx,map_zero]
  have hr : RegularOffOrigin (liftCoords F E (p ∘ x)) (extendMap E p (injR F E A h))
      (fun j => onRows (extendMap E p) (s.matrix E x g j)) := by
    rw [extendMap_right,s.restrict E x g p]
    exact s.regular E hx' hi hg
  have hc := union_dim (D.extend E) (D'.extend E) (D''.extend E)
    (extendMap E f) (extendMap E p) (extendMap_surj E hf) (extendMap_surj E hp) hj
    (extendMap_span E (coord_mem x f)) (extendMap_span E (coord_mem x p))
    (lift_layer_one E hh) ((ha _).mpr dvd_rfl) hmul (fun b hb =>
      map_dvd (extendMap E p) ((ha b).mp hb)) (s.entries E x hg) hr
  rw [s.restrict E x g f,s.restrict E x g p] at hc
  exact hc

#print axioms Sweep.union
#print axioms Sweep.difference
end Kap15.Moving
end

