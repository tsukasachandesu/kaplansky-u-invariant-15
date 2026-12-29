import RatSide
/-!
# Comparing dimensions before and after a change of coordinates
-/
namespace Kap15.Section
open Submodule Hilbert Hilbert.Graded
open scoped Pointwise
variable {F K E L : Type} [Field F] [Field K] [Field E] [Field L] {ι κ : Type}

theorem extend_cols_over [Algebra F K] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L] (f : K →ₐ[F] L)
    (a : κ → ι → K) :
    span E ((fun v : ι → K => fun i => f (v i)) '' (span F (Set.range a) : Set (ι → K))) =
    span E (Set.range (fun j i => f (a j i))) := by
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨v,hv,rfl⟩
    let P := span E (Set.range (fun j i => f (a j i)))
    have he : (coordMap ι f) v ∈ P.restrictScalars F := by
      apply (show span F (Set.range a) ≤ (P.restrictScalars F).comap (coordMap ι f) from ?_) hv
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (show (fun i => f (a j i)) ∈ P from subset_span ⟨j,rfl⟩)
    exact he
  · apply span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨a j,subset_span ⟨j,rfl⟩,rfl⟩


theorem Relates.act_eq [Fintype ι] [DecidableEq ι] [Algebra F K]
    {a c : κ → ι → K} {σ : ι → κ} {d : K}
    (h : Relates a c σ d) (V : Submodule F K) :
    Line.actSize V (span F (Set.range a)) = Line.actSize V (span F (Set.range c)) :=
  funext fun n => h.dim_eq (V^n)

end Kap15.Section
#print axioms Kap15.Section.extend_cols_over
#print axioms Kap15.Section.Relates.act_eq
