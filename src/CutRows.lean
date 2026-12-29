import CutSaturation

/-! Homogeneous row spaces on a cone and restriction to a subcone. -/
noncomputable section
namespace Kap15.Moving
open Submodule Dilation Polynomial
open scoped Pointwise

variable {K A B σ τ ι κ : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {x : σ → A} {y : τ → B} {g : κ → ι → A} {d : κ → ℕ}

def rows (K : Type) [Field K] {A σ κ ι : Type} [CommRing A] [Algebra K A]
    (x : σ → A) (g : κ → ι → A) (n : ℕ) : Submodule K (ι → A) :=
  (span A (Set.range g)).restrictScalars K ⊓ Submodule.pi Set.univ (fun _ => layer K x n)

theorem mem_rows {v : ι → A} {n : ℕ} :
    v ∈ rows K x g n ↔ v ∈ span A (Set.range g) ∧ ∀ i, v i ∈ layer K x n := by
  simp [rows, Submodule.mem_pi]

instance rows_finite [Fintype σ] [Fintype ι] (x : σ → A) (g : κ → ι → A) (n : ℕ) :
    FiniteDimensional K (rows K x g n) := by
  have hv : (layer K x n).FG := (fg_span (Set.finite_range x)).pow n
  have hf : (Submodule.pi Set.univ (fun _ : ι => layer K x n)).FG :=
    Submodule.fg_pi (fun _ => hv)
  letI := Module.Finite.of_fg hf
  exact Submodule.finiteDimensional_of_le (show rows K x g n ≤ _ from inf_le_right)

def onRows (f : A →ₐ[K] B) : (ι → A) →ₗ[K] (ι → B) where
  toFun b := f ∘ b
  map_add' _ _ := funext fun _ => map_add f _ _
  map_smul' _ _ := funext fun _ => map_smul f _ _

theorem Dilation.natural (D : Dilation K x) (E : Dilation K y)
    (f : A →ₐ[K] B) (hx : ∀ i, f (x i) ∈ span K (Set.range y)) (a : A) :
    Polynomial.mapAlgHom f (D.toAlgHom a) = E.toAlgHom (f a) := by
  have he : (Polynomial.mapAlgHom f).comp D.toAlgHom = E.toAlgHom.comp f := by
    apply AlgHom.ext_of_adjoin_eq_top D.generates
    rintro _ ⟨i,rfl⟩
    simp only [AlgHom.comp_apply,D.coord,E.linear (hx i),map_mul]
    simp
  exact DFunLike.congr_fun he a

theorem Dilation.natural_part (D : Dilation K x) (E : Dilation K y)
    (f : A →ₐ[K] B) (hx : ∀ i, f (x i) ∈ span K (Set.range y)) (b : ι → A) (n : ℕ) :
    onRows f (D.part n b) = E.part n (onRows f b) := by
  ext i
  change f ((D.toAlgHom (b i)).coeff n) = (E.toAlgHom (f (b i))).coeff n
  rw [← Polynomial.coeff_mapAlgHom_apply,D.natural E f hx]

theorem layer_map {f : A →ₐ[K] B} (hx : ∀ i, f (x i) ∈ span K (Set.range y))
    {a : A} {n : ℕ} (ha : a ∈ layer K x n) : f a ∈ layer K y n := by
  have h : (span K (Set.range x)).map f.toLinearMap ≤ span K (Set.range y) := by
    rw [Submodule.map_le_iff_le_comap]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hx)
  have ht : f a ∈ (layer K x n).map f.toLinearMap := ⟨_,ha,rfl⟩
  rw [layer,Submodule.map_pow] at ht
  exact pow_le_pow_left' h n ht

variable [Fintype κ]

theorem onRows_mem {f : A →ₐ[K] B} (hx : ∀ i, f (x i) ∈ span K (Set.range y))
    {v : ι → A} {n : ℕ} (hv : v ∈ rows K x g n) :
    onRows f v ∈ rows K y (fun j => onRows f (g j)) n := by
  obtain ⟨h,h'⟩ := mem_rows.mp hv
  refine mem_rows.mpr ⟨?_,fun i => layer_map hx (h' i)⟩
  obtain ⟨s,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun j => f (s j),?_⟩
  ext i
  simp [onRows,Finset.sum_apply]

theorem map_rows (D : Dilation K x) (E : Dilation K y) (f : A →ₐ[K] B)
    (hf : Function.Surjective f) (hx : ∀ i, f (x i) ∈ span K (Set.range y))
    (hg : ∀ j i, g j i ∈ layer K x (d j)) (n : ℕ) :
    (rows K x g n).map (onRows f) = rows K y (fun j => onRows f (g j)) n := by
  apply le_antisymm
  · exact Submodule.map_le_iff_le_comap.mpr fun _ hb => onRows_mem hx hb
  intro b hb
  obtain ⟨h,h'⟩ := mem_rows.mp hb
  obtain ⟨s,hs⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  choose t ht using fun j => hf (s j)
  let v := ∑ j, t j • g j
  have hv : v ∈ span A (Set.range g) := (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨t,rfl⟩
  have he : onRows f v = b := by
    rw [← hs]
    ext i
    simp [onRows,Finset.sum_apply,v,ht]
  refine ⟨D.part n v, mem_rows.mpr ⟨D.part_span hg hv n,fun i => D.piece _ _⟩,?_⟩
  rw [D.natural_part E f hx,he,E.part_self h']

#print axioms map_rows
end Kap15.Moving
end

