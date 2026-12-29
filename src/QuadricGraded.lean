import Mathlib

/-!
# The grading on a quotient by a homogeneous ideal

The projections of a graded algebra preserve a homogeneous ideal.
Consequently the images of the graded pieces remain independent.
-/
noncomputable section
namespace Kap15.QuadricCycle.Grad
open DirectSum
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (V : ℕ → Submodule R A) [GradedAlgebra V] (J : Ideal A)

def pieces (i : ℕ) : Submodule R (A ⧸ J) :=
  (V i).map (Ideal.Quotient.mkₐ R J).toLinearMap

theorem pieces_independent (hJ : J.IsHomogeneous V) :
    iSupIndep (pieces V J) := by
  intro i
  let π := (Ideal.Quotient.mkₐ R J).toLinearMap
  let U := LinearMap.ker ((π).comp (GradedAlgebra.proj V i))
  have hsub : (⨆ j, ⨆ _ : j ≠ i, pieces V J j) ≤ U.map π := by
    refine iSup_le fun j => iSup_le fun hj => Submodule.map_mono ?_
    intro x hx
    change π (GradedAlgebra.proj V i x) = 0
    rw [GradedAlgebra.proj_apply,decompose_of_mem_ne V hx hj,map_zero]
  rw [Submodule.disjoint_def]
  rintro _ ⟨x,hx,rfl⟩ hy
  obtain ⟨y,hy',he⟩ := hsub hy
  change π (GradedAlgebra.proj V i y) = 0 at hy'
  change π y = π x at he
  have hj : x-y ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (x-y) = 0
    rw [map_sub,he,sub_self]
  have hp := Ideal.Quotient.eq_zero_iff_mem.mpr (hJ i hj)
  change π (GradedAlgebra.proj V i (x-y)) = 0 at hp
  rw [map_sub,map_sub,hy',sub_zero,GradedAlgebra.proj_apply,
    decompose_of_mem_same V hx] at hp
  exact hp

theorem pieces_span : (⨆ i, pieces V J i) = ⊤ := by
  unfold pieces
  rw [←Submodule.map_iSup,(DirectSum.Decomposition.isInternal V).submodule_iSup_eq_top,
    Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective R J)

def graded (hJ : J.IsHomogeneous V) : GradedAlgebra (pieces V J) where
  one_mem := ⟨1,SetLike.one_mem_graded V,map_one (Ideal.Quotient.mkₐ R J)⟩
  mul_mem := by
    rintro i j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,SetLike.mul_mem_graded hx hy,map_mul (Ideal.Quotient.mkₐ R J) x y⟩
  toDecomposition := (isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (pieces_independent V J hJ) (pieces_span V J)).chooseDecomposition

end Kap15.QuadricCycle.Grad
#print axioms Kap15.QuadricCycle.Grad.graded
