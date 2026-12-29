import BasisColumn
import LineCoordinates

/-!
# Invariance under a simultaneous invertible change of coordinates
-/

namespace Kap15.Section
open Submodule Matrix Hilbert Hilbert.Graded
open scoped Pointwise
variable {F K L : Type} [Field F] [Field K] [Field L]
    {ι κ : Type} [Fintype ι] [DecidableEq ι]

def Relates (a c : κ → ι → K) (σ : ι → κ) (d : K) : Prop :=
  minor a σ ≠ 0 ∧ d ≠ 0 ∧ ∀ j, d • a j = ∑ i, c j i • a (σ i)

theorem Relates.map {a c : κ → ι → K} {σ : ι → κ} {d : K}
    (h : Relates a c σ d) (f : K →+* L) :
    Relates (fun j i => f (a j i)) (fun j i => f (c j i)) σ (f d) := by
  refine ⟨by rw [map_minor];exact (map_ne_zero f).mpr h.1,(map_ne_zero f).mpr h.2.1,?_⟩
  intro j
  ext k
  have he := congrArg f (congrFun (h.2.2 j) k)
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,map_sum,map_mul] at he ⊢
  exact he

theorem Relates.dim_eq [Algebra F K] {a c : κ → ι → K} {σ : ι → κ} {d : K}
    (h : Relates a c σ d) (V : Submodule F K) :
    dim (V • span F (Set.range a)) = dim (V • span F (Set.range c)) := by
  let g := LinearMap.lsmul K (ι → K) d
  let f := (rows a σ)ᵀ.mulVecLin
  have hg : Function.Injective g := smul_right_injective _ h.2.1
  have hf : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero
    (M := (rows a σ)ᵀ) (by rw [det_transpose];exact h.1)
  have hfg : (g.restrictScalars F) ∘ a = (f.restrictScalars F) ∘ c := by
    funext j
    change d • a j = (rows a σ)ᵀ *ᵥ c j
    rw [mulVec_transpose,vecMul_eq_sum]
    exact h.2.2 j
  rw [linear_action_dim g hg,linear_action_dim f hf (span F (Set.range c)),
    Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp,hfg]

omit [Fintype ι] [DecidableEq ι] in

theorem extend_cols [Algebra F K] [Algebra F L] (f : K →ₐ[F] L)
    (a : κ → ι → K) :
    span L ((fun v : ι → K => fun i => f (v i)) '' (span F (Set.range a) : Set (ι → K))) =
    span L (Set.range (fun j i => f (a j i))) := by
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨v,hv,rfl⟩
    let P := span L (Set.range (fun j i => f (a j i)))
    have he : (coordMap ι f) v ∈ P.restrictScalars F := by
      apply (show span F (Set.range a) ≤ (P.restrictScalars F).comap (coordMap ι f) from ?_) hv
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (show (fun i => f (a j i)) ∈ P from subset_span ⟨j,rfl⟩)
    exact he
  · apply span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨a j,subset_span ⟨j,rfl⟩,rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem full_cols [Algebra F K] (a : κ → ι → K)
    (hs : span K (span F (Set.range a) : Set (ι → K)) = ⊤) :
    span K (Set.range a) = ⊤ := by
  rw [eq_top_iff,← hs]
  exact span_le.mpr (show span F (Set.range a) ≤ (span K _).restrictScalars F from
    span_le.mpr fun _ hx => subset_span hx)

end Kap15.Section
#print axioms Kap15.Section.Relates.dim_eq
