import PlaneLine

/-!
# Reflection and normalization on a line

The two-coordinate reflection preserves the span over the field of
definition. Multiplying all coordinates by a scalar then preserves the
dimensions of all the homogeneous pieces.
-/

namespace Kap15.Hilbert
open Submodule Module Kap15.Hilbert.Graded
open scoped Pointwise
variable {K T : Type} [Field K] [Field T] [Algebra K T]

theorem pair_sum_ne {n : ℕ} {a : Fin n → K} (ha : Aniso a) (i j : Fin n) (hij : i ≠ j) :
    a i + a j ≠ 0 := by
  intro h
  let x : Fin n → K := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
  have he (k) : a k * x k ^ 2 = (if k = i then a i else 0) + (if k = j then a j else 0) := by
    by_cases hi : k = i
    · subst k; simp [x,hij]
    by_cases hj : k = j
    · subst k; simp [x,hij.symm]
    simp [x,hi,hj]
  have hx := ha x (by simp_rw [he];rw [Finset.sum_add_distrib];simpa using h)
  have := congrFun hx i
  simp [x,hij] at this

theorem reflect_span [NeZero (2 : K)] {n : ℕ} {a : Fin n → K}
    (ha : ∀ i, a i ≠ 0) (hs : ∀ i j, i ≠ j → a i + a j ≠ 0)
    {x : Fin n → T} (hx : ∑ k, algebraMap K T (a k) * x k ^ 2 = 0) (hx' : x ≠ 0) (j : Fin n) :
    ∃ y : Fin n → T, y j ≠ 0 ∧ (∑ k, algebraMap K T (a k) * y k ^ 2) = 0 ∧
      span K (Set.range y) = span K (Set.range x) := by
  by_cases hj : x j = 0
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx'
    change x i ≠ 0 at hi
    have hij : i ≠ j := by rintro rfl;exact hi hj
    let c := fun k => algebraMap K T (a k)
    let d := a i + a j
    let e := (2 * a i) • x i
    let y (k : Fin n) := d • x k - (if k = i then e else 0) - (if k = j then e else 0)
    have he : e ≠ 0 := smul_ne_zero (mul_ne_zero (NeZero.ne _) (ha i)) hi
    have hyj : y j = -e := by simp [y,hij.symm,hj]
    refine ⟨y,hyj.symm ▸ neg_ne_zero.mpr he,?_,?_⟩
    · have eq (k : Fin n) : c k * y k ^ 2 = (algebraMap K T d)^2 * (c k * x k ^ 2) +
          (if k = j then c j * e^2 else 0) - (if k = i then c j * e^2 else 0) := by
        by_cases hki : k = i
        · subst k
          simp [y,hij,d,e,c,Algebra.smul_def,map_ofNat]
          ring
        by_cases hkj : k = j
        · subst k
          simp [y,hij.symm,hj,c]
        simp [y,hki,hkj,Algebra.smul_def]
        ring
      change (∑ k, c k * y k^2) = 0
      simp_rw [eq]
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
        show ∑ k, c k * x k^2 = 0 from hx]
      simp
    · have step (W : Submodule K T) (he : e ∈ W) (k) :
          (if k = i then e else 0) + (if k = j then e else 0) ∈ W :=
        add_mem (by split;exact he;exact W.zero_mem) (by split;exact he;exact W.zero_mem)
      apply le_antisymm
      · apply span_le.mpr
        rintro _ ⟨k,rfl⟩
        have hm : e ∈ span K (Set.range x) := smul_mem _ _ (subset_span ⟨i,rfl⟩)
        unfold y
        rw [sub_sub]
        exact sub_mem (smul_mem _ _ (subset_span ⟨k,rfl⟩)) (step _ hm k)
      · let W := span K (Set.range y)
        have hm : e ∈ W := by
          have ht : y j ∈ W := subset_span ⟨j,rfl⟩
          rwa [hyj,neg_mem_iff] at ht
        apply span_le.mpr
        rintro _ ⟨k,rfl⟩
        have ht : y k ∈ W := subset_span ⟨k,rfl⟩
        unfold y at ht
        rw [sub_sub] at ht
        have hdk : d • x k ∈ W := by simpa using add_mem ht (step W hm k)
        have hd : d ≠ 0 := hs i j hij
        simpa only [inv_smul_smul₀ hd] using! W.smul_mem d⁻¹ hdk
  exact ⟨x,hj,hx,rfl⟩


theorem line_scale_span (K : Type) [Field K] [Algebra K T]
    {n : ℕ} (u : T) (x : Fin n → T) :
    span K (Set.range (fun i => u * x i)) = (K ∙ u) * span K (Set.range x) := by
  rw [span_mul_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨u,rfl,x i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨a,ha,_,⟨i,rfl⟩,rfl⟩
    rw [Set.mem_singleton_iff.mp ha]
    exact ⟨i,rfl⟩

theorem line_scale_rank {m : ℕ} {u : T} (hu : u ≠ 0) (x : Fin m → T)
    (A : Submodule K T) (n : ℕ) :
    finrank K ((span K (Set.range (fun i => u * x i))) ^ n * A : Submodule K T) =
    finrank K ((span K (Set.range x)) ^ n * A : Submodule K T) := by
  have he : (K ∙ u) ^ n = K ∙ (u ^ n) := by rw [Submodule.span_pow,Set.singleton_pow]
  rw [line_scale_span,mul_pow,he,mul_assoc]
  have ht := dim_mul (pow_ne_zero n hu) ((span K (Set.range x)) ^ n * A)
  unfold dim at ht
  exact_mod_cast ht

end Kap15.Hilbert
