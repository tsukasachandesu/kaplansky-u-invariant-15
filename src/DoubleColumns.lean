import BasisRank

/-!
# Doubling the column list for a quadratic extension
-/

noncomputable section
namespace Kap15.Section
open Submodule Hilbert Hilbert.Graded
open scoped Pointwise
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]
    {ι κ : Type} {M N : Type} [AddCommGroup M] [Module F M] [Module R M] [IsScalarTower F R M]
    [AddCommGroup N] [Module F N] [Module S N] [IsScalarTower F S N]

def doubled (p : R) (u v : κ → ι → R) : κ ⊕ κ → ι ⊕ ι → R :=
  Sum.elim (fun j => Sum.elim (u j) (v j))
    (fun j => Sum.elim (fun i => -p * v j i) (u j))

def offsets (κ : Type) : κ ⊕ κ → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem map_doubled (f : R →+* S) (p : R) (u v : κ → ι → R) :
    (fun j i => f (doubled p u v j i)) = doubled (f p) (fun j i => f (u j i))
        (fun j i => f (v j i)) := by
  funext j i
  cases j <;> cases i <;> simp [doubled]

theorem doubled_full [Fintype ι] [DecidableEq ι] [IsDomain R] (p : R)
    {u v : κ → ι → R} {σ : ι → κ} {D : R} (hD : D ≠ 0)
    (hu : ∀ i, u (σ i) = Pi.single i D) (hv : ∀ i, v (σ i) = 0) :
    ∃ τ, minor (doubled p u v) τ ≠ 0 := by
  refine ⟨Sum.map σ σ,?_⟩
  have he : rows (doubled p u v) (Sum.map σ σ) =
      Matrix.diagonal (fun _ : ι ⊕ ι => D) := by
    ext j i
    cases j <;> cases i <;>
      simp [rows,doubled,hu,hv,Matrix.diagonal_apply,Pi.single_apply,eq_comm]
  rw [minor,he,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => hD

theorem band_map (f : R →ₐ[F] S) (g : M →ₗ[F] N)
    (h : ∀ r x, g (r • x) = f r • g x)
    (V : Submodule F R) (w : κ → ℕ) (v : κ → M) (s : Finset κ) (n : ℕ) :
    (band V w v s n).map g = band (V.map f.toLinearMap) w (g ∘ v) s n := by
  simp only [band,Submodule.map_iSup,by_vector,← Submodule.map_pow,← Submodule.map_comp]
  refine iSup_congr fun j => iSup_congr fun _ => congrArg
    (fun l : R →ₗ[F] N => Submodule.map l (V^(n+w j))) ?_
  exact LinearMap.ext fun p => h p (v j)

variable [Fintype κ]

theorem split_columns (V : Submodule F R) (w : κ ⊕ κ → M)
    {a c : κ → M} (ha : ∀ j, w (Sum.inl j) = a j) (hc : ∀ j, w (Sum.inr j) = c j) (n : ℕ) :
    band V (offsets κ) w Finset.univ n =
      V^(n+1) • span F (Set.range a) ⊔ V^n • span F (Set.range c) := by
  simp only [band,Finset.mem_univ,iSup_pos]
  rw [iSup_sum]
  simp only [offsets,Sum.elim_inl,Sum.elim_inr,ha,hc,Nat.add_zero,
    span_range_eq_iSup,Submodule.smul_iSup]

theorem split_map (f : R →ₐ[F] S) (g : M →ₗ[F] N)
    (h : ∀ r x, g (r • x) = f r • g x)
    (V : Submodule F R) (w : κ ⊕ κ → M) {a c : κ → N}
    (ha : ∀ j, g (w (Sum.inl j)) = a j) (hc : ∀ j, g (w (Sum.inr j)) = c j) (n : ℕ) :
    (band V (offsets κ) w Finset.univ n).map g =
      (V.map f.toLinearMap)^(n+1) • span F (Set.range a) ⊔
      (V.map f.toLinearMap)^n • span F (Set.range c) := by
  rw [band_map f g h]
  exact split_columns _ _ ha hc _

def combine (ι : Type) (f : R →ₐ[F] S) (z : S) : (ι ⊕ ι → R) →ₗ[F] (ι → S) where
  toFun v := fun i => f (v (Sum.inl i)) + z * f (v (Sum.inr i))
  map_add' x y := by ext; simp only [Pi.add_apply,map_add,mul_add];ring
  map_smul' a x := by
    ext
    simp only [Pi.smul_apply,RingHom.id_apply,Algebra.smul_def,map_mul,AlgHom.commutes]
    ring

theorem combine_mul (f : R →ₐ[F] S) (z : S) (x : R) (y : ι ⊕ ι → R) :
    combine ι f z (x • y) = f x • combine ι f z y := by
  ext i
  change f (x * y (.inl i)) + z * f (x * y (.inr i)) = f x * (f (y (.inl i)) + z * f (y (.inr i)))
  rw [map_mul,map_mul];ring

omit [Fintype κ] in
theorem combine_first (f : R →ₐ[F] S) (z : S) (p : R) (u v : κ → ι → R) (j : κ) :
    combine ι f z (doubled p u v (.inl j)) = (fun i => f (u j i) + z * f (v j i)) := rfl

omit [Fintype κ] in
theorem combine_second (f : R →ₐ[F] S) {z : S} {p : R} (hz : z^2 = -f p)
    (u v : κ → ι → R) (j : κ) :
    combine ι f z (doubled p u v (.inr j)) = z • (fun i => f (u j i) + z * f (v j i)) := by
  ext i
  change f (-p * v j i) + z * f (u j i) = z * (f (u j i) + z * f (v j i))
  rw [map_mul,map_neg,←hz];ring

end Kap15.Section
#print axioms Kap15.Section.doubled_full
#print axioms Kap15.Section.split_map
