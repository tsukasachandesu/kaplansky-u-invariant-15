import ConeSlices
import ConePoint
import PrimeFiltration

/-! A hyperplane quotient supported on the smaller quadric controls
the first difference of the original Hilbert polynomial. -/
namespace Kap15.Hilbert.Cone
open Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F T : Type} [Field F] [Field T] [Algebra F T]
    {V U : Submodule F T} {k m N : ℕ} {c : Fin m → F}

theorem even_unshift {f : Seq} (h : EvenSection k (fun n => f (N+n))) :
    EvenSection k f := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N+j,?_⟩
  intro i hi
  obtain ⟨r,he⟩ := Nat.exists_eq_add_of_le (show N ≤ i by omega)
  rw [he]
  have hr := hj r (by omega)
  simpa only [value,Nat.add_assoc] using hr

theorem weak_of_slice (hG : GrowthParity k c) (hv : V.FG) (hu : U.FG)
    {z : Fin m → T} {x y : T} (hx0 : x ≠ 0) (hx : x ∈ V) (hy : y ∈ V)
    (hz : space F z ≤ V) (hq : (∑ i, algebraMap F T (c i) * z i ^ 2) = x*y)
    (h : V^(N+1) = (space F z ⊔ F ∙ x)*V^N)
    (hd : TailDeg (k+1+1) (sectionDim V U)) : WeakSection (k+1) (sectionDim V U) := by
  obtain ⟨B,Z,hb,hZ,hle,hq',he⟩ := slice_data hv (space_fg z) hu hz hx hx0 hy h
  have hxy : x*y ∈ space F z ^ 2 := by
    rw [←hq]
    apply sum_mem
    intro i _
    rw [←Algebra.smul_def]
    exact smul_mem _ _ (pow_mem_pow _ (space_mem F z i) 2)
  have hmul (n) (u) (hmem : u ∈ space F z ^ n * B) :
      (∑ i, algebraMap F T (c i) * z i ^ 2) * u ∈ Z (n+2) := by
    rw [hq]
    apply hq' n u hmem
    rw [Nat.add_comm,pow_add,mul_assoc]
    exact mul_mem_mul hxy hmem
  have hr : TailDeg (k+1) (fun n => dim (space F z ^ n * B) - dim (Z n)) := by
    rw [funext he]
    exact tail_iff.mpr ((tail_iff.mp (show TailDeg (k+1) (diff (sectionDim V U)) from hd)).shift N)
  have hh := parity_quotient hG hb hZ hle hmul hr
  rw [funext he] at hh
  exact weak_iff_diff.mpr (even_unshift hh)

end Kap15.Hilbert.Cone
