import ColumnBand
import MinorContent

/-!
# The initial independent columns, before adjoining more generators
-/

noncomputable section
namespace Kap15.Section
open Submodule Hilbert Hilbert.Graded Matrix
open scoped Pointwise

variable {F R S : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S]
    {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem map_minor (f : R →+* S) (v : κ → ι → R) (σ : ι → κ) :
    minor (fun j i => f (v j i)) σ = f (minor v σ) :=
  (f.map_det (rows v σ)).symm

theorem independent_sum [IsDomain R] {v : κ → ι → R} {σ : ι → κ} (hv : minor v σ ≠ 0) :
    Function.Injective (fun c : ι → R => ∑ i, c i • v (σ i)) := by
  intro c d he
  apply Matrix.mulVec_injective_of_det_ne_zero (M := (rows v σ)ᵀ)
    (by rw [det_transpose];exact hv)
  rw [mulVec_transpose,mulVec_transpose,vecMul_eq_sum,vecMul_eq_sum]
  exact he

def composeColumns (F : Type) [Field F] [Algebra F R]
    (v : ι → ι → R) (U : ι → Submodule F R) :
    (∀ i, U i) →ₗ[F] (ι → R) where
  toFun c := ∑ i, (c i : R) • v i
  map_add' c d := by simp only [Pi.add_apply,Submodule.coe_add,add_smul,Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,smul_assoc,Finset.smul_sum,
      RingHom.id_apply]

variable {V : Submodule F R} {v : κ → ι → R} {w : κ → ℕ} {σ : ι → κ}

theorem basis_band [Fintype κ] [DecidableEq κ] (n : ℕ) :
    band V w v (Finset.univ.image σ) n =
      LinearMap.range (composeColumns F (v ∘ σ) (fun i => V^(n+w (σ i)))) := by
  apply le_antisymm
  · rw [band_le]
    intro j hj p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    let U := fun i => V^(n+w (σ i))
    let c : ∀ i, U i := Pi.single i ⟨p,hp⟩
    refine ⟨c,?_⟩
    change ∑ k, (c k : R) • v (σ k) = _
    rw [Finset.sum_eq_single i]
    · simp [c]
    · intro k _ hk
      rw [show c k = 0 from Pi.single_eq_of_ne hk _]
      simp
    · simp
  · rintro _ ⟨c,rfl⟩
    exact sum_mem fun i _ =>
      into_band (Finset.mem_image_of_mem σ (Finset.mem_univ i)) (c i).2

theorem basis_size [IsDomain R] [Fintype κ] [DecidableEq κ] (hv : V.FG)
    (hn : minor v σ ≠ 0) (w : κ → ℕ) (n : ℕ) :
    dim (band V w v (Finset.univ.image σ) n) = ∑ i, growth V (n+w (σ i)) := by
  let U := fun i => V^(n+w (σ i))
  let f := composeColumns F (v ∘ σ) U
  have hf : Function.Injective f := by
    intro c d he
    have h : (fun i => (c i : R)) = fun i => (d i : R) := independent_sum hn he
    exact funext fun i => Subtype.ext (congrFun h i)
  have : ∀ i, Module.Finite F (U i) := fun i => Module.Finite.iff_fg.mpr (hv.pow _)
  rw [basis_band,dim,←(LinearEquiv.ofInjective f hf).finrank_eq,Module.finrank_pi_fintype]
  simp only [Nat.cast_sum,growth,dim,U]

theorem basis_delta [IsDomain R] [Fintype κ] [DecidableEq κ] {deg : R → ℕ} {d : ℕ}
    (hv : LinearGrowth V deg d) (hn : minor v σ ≠ 0) (w : κ → ℕ) (n : ℕ) :
    delta d (fun k => dim (band V w v (Finset.univ.image σ) k)) n =
      ∑ i, ((n : ℤ) + w (σ i) + d + 1) := by
  have he : (fun k => dim (band V w v (Finset.univ.image σ) k)) =
      ∑ i, (fun k => growth V (w (σ i)+k)) := by
    ext k
    simp only [Finset.sum_apply,basis_size hv.fg hn,Nat.add_comm k]
  rw [he,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [delta_shift,hv.size]
  omega

end Kap15.Section
#print axioms Kap15.Section.basis_delta
