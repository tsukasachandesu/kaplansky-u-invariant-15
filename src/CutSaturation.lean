import CutGrading
import MotionGeneric

/-!
# From local regularity to regularity in high degrees

Use the ideal of the vertex to bound the homogeneous pieces of the
kernel of multiplication modulo a homogeneous set of rows.
-/
noncomputable section
namespace Kap15.Moving.Dilation
open Polynomial Submodule Filter
open scoped Pointwise
variable {K A σ ι κ : Type} [Field K] [CommRing A] [Algebra K A] {x : σ → A}
    (D : Dilation K x) {g : κ → ι → A} {d : κ → ℕ}

theorem part_span (hg : ∀ j i, g j i ∈ layer K x (d j)) {b : ι → A}
    (hb : b ∈ span A (Set.range g)) (n : ℕ) : D.part n b ∈ span A (Set.range g) := by
  induction hb using Submodule.span_induction generalizing n with
  | mem w hw =>
    obtain ⟨j,rfl⟩ := hw
    have he : D.part n (g j) = if n = d j then g j else 0 := by
      ext i
      simp only [part,D.homogeneous (hg j i),coeff_C_mul_X_pow]
      split <;> rfl
    rw [he]
    split
    · exact subset_span (Set.mem_range_self j)
    · exact zero_mem _
  | zero =>
    have hz : D.part n (0 : ι → A) = 0 := by ext i; simp [part]
    rw [hz]
    exact zero_mem _
  | add y z _ _ hy hz => rw [part_add]; exact add_mem (hy n) (hz n)
  | smul c y _ hy =>
    rw [part_smul]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hy p.2)

theorem part_smul_piece {m : ℕ} {a : A} (ha : a ∈ layer K x m)
    (b : ι → A) (n : ℕ) : D.part (m+n) (a • b) = a • D.part n b := by
  ext i
  simp only [part, Pi.smul_apply,smul_eq_mul,map_mul,D.homogeneous ha]
  rw [mul_comm (C a * _),← mul_assoc,add_comm m,coeff_mul_X_pow,coeff_mul_C,mul_comm]

variable [Fintype ι] [IsNoetherianRing A]

theorem part_multiple (hg : ∀ j i, g j i ∈ layer K x (d j)) {b : ι → A}
    (hb : ∀ i, x i ∈ (rowIdeal g b).radical) :
    ∀ᶠ n : ℕ in atTop, ∀ c : A, D.part n (c • b) ∈ span A (Set.range g) := by
  have he : Ideal.span (Set.range x) ≤ (rowIdeal g b).radical :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr hb)
  obtain ⟨r,hr⟩ := Ideal.exists_pow_le_of_le_radical_of_fg he (IsNoetherian.noetherian _)
  let s := Finset.univ.sup fun i => (D.toAlgHom (b i)).natDegree
  filter_upwards [eventually_gt_atTop (r+s)] with n hn c
  rw [part_smul]
  apply Submodule.sum_mem
  intro p hp
  have ep : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases hm : r ≤ p.1
  · have hmem : (D.toAlgHom c).coeff p.1 ∈ rowIdeal g b :=
      hr (Ideal.pow_le_pow_right hm (layer_ideal (D.piece c p.1)))
    rw [← D.part_smul_piece (D.piece c p.1)]
    exact D.part_span hg hmem _
  · have hv : D.part p.2 b = 0 := by
      ext i
      have hi : (D.toAlgHom (b i)).natDegree ≤ s :=
        Finset.le_sup (f := fun l => (D.toAlgHom (b l)).natDegree) (Finset.mem_univ i)
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hv,smul_zero]
    exact zero_mem _

include D in
theorem regular_high (hg : ∀ j i, g j i ∈ layer K x (d j))
    {h : A} (hr : RegularOffOrigin x h g) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ι → A, (∀ i, b i ∈ layer K x n) →
      h • b ∈ span A (Set.range g) → b ∈ span A (Set.range g) := by
  let I := (span A (Set.range g)).comap (h • (LinearMap.id : Module.End A (ι → A)))
  obtain ⟨m,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian I)
  have hgen (j : Fin m) : s j ∈ I := hs ▸ subset_span (Set.mem_range_self j)
  have he : ∀ᶠ n : ℕ in atTop, ∀ j, ∀ c : A,
      D.part n (c • s j) ∈ span A (Set.range g) :=
    Filter.eventually_all.mpr (fun j => D.part_multiple hg (hr (s j) (hgen j)))
  filter_upwards [he] with n hn b hb hm
  have hb' : b ∈ span A (Set.range s) := hs.symm ▸ (show b ∈ I from hm)
  rw [← D.part_self hb]
  suffices h : ∀ c : A, D.part n (c • b) ∈ span A (Set.range g) by
    simpa using h 1
  clear hb hm
  induction hb' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    exact hn j
  | zero =>
    intro c
    simpa [smul_zero] using (D.part_span hg (zero_mem _) n)
  | add y z _ _ hy hz =>
    intro c
    rw [smul_add,D.part_add]
    exact add_mem (hy c) (hz c)
  | smul a y _ hy =>
    intro c
    rw [smul_smul]
    exact hy _

#print axioms regular_high
end Kap15.Moving.Dilation
end

