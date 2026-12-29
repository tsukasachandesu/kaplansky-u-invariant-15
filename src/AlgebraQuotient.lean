import PrimeFiltration

/-! Lift a finite set of coordinates to a polynomial domain.
The images in an arbitrary algebra are measured as a graded quotient
inside a field by taking the kernel in each degree. -/
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F P R T : Type} [Field F] [CommRing P] [CommRing R] [Field T]
    [Algebra F P] [Algebra F R] [Algebra F T] {m : ℕ}

theorem map_coords {A B : Type} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    (f : A →ₐ[F] B) (w : Fin m → A) :
    (span F (Set.range w)).map f.toLinearMap = span F (Set.range (fun i => f (w i))) := by
  rw [map_span,← Set.range_comp]
  rfl

set_option maxHeartbeats 700000 in
theorem quotient_model (j : P →ₐ[F] T) (hj : Function.Injective j)
    (g : P →ₐ[F] R) {a : Fin m → F} (w : Fin m → P)
    (hq : (∑ i, algebraMap F R (a i) * g (w i) ^ 2) = 0)
    {U : Submodule F P} (hu : U.FG) :
    let V := space F (fun i => j (w i))
    let B := U.map j.toLinearMap
    ∃ Z : ℕ → Submodule F T, Coherent V Z ∧ (∀ n, Z n ≤ V^n * B) ∧
      (∀ n u, u ∈ V^n * B → (∑ i, algebraMap F T (a i) * j (w i) ^ 2) * u ∈ Z (n+2)) ∧
      (∀ n, dim (V^n * B) - dim (Z n) =
        dim ((span F (Set.range fun i => g (w i)))^n * U.map g.toLinearMap)) := by
  intro V B
  let W := span F (Set.range w)
  let A := fun n : ℕ => W^n * U
  let I := LinearMap.ker g.toLinearMap
  let Z := fun n => (A n ⊓ I).map j.toLinearMap
  have hw : W.FG := fg_span (Set.finite_range w)
  have hj' : W.map j.toLinearMap = V := map_coords j w
  have hb (n : ℕ) : (A n).map j.toLinearMap = V^n*B := by
    unfold A
    rw [Submodule.map_mul,Submodule.map_pow,hj']
  have ha (n : ℕ) : A (n+1) = W*A n := by
    unfold A
    rw [pow_succ',mul_assoc]
  refine ⟨Z,?_,?_,?_,?_⟩
  · intro n
    change V * Z n ≤ Z (n+1)
    unfold Z
    rw [←hj',←Submodule.map_mul,ha]
    apply Submodule.map_mono
    apply le_inf (mul_le_mul' le_rfl inf_le_left)
    apply Submodule.mul_le.mpr
    intro u _ v hv
    change g (u*v) = 0
    rw [map_mul,show g v = 0 from hv.2,mul_zero]
  · intro n
    rw [←hb]
    exact Submodule.map_mono inf_le_left
  · intro n u h
    rw [←hb] at h
    obtain ⟨t,ht,rfl⟩ := h
    let r := ∑ i, algebraMap F P (a i) * w i ^ 2
    have hr : r ∈ W^2 := by
      apply sum_mem
      intro i hi
      rw [← Algebra.smul_def]
      exact smul_mem _ _ (W.pow_mem_pow (subset_span ⟨i,rfl⟩) 2)
    have hg : g r = 0 := by
      simpa only [r,map_sum,map_mul,map_pow,AlgHom.commutes] using hq
    refine ⟨r*t,⟨?_,?_⟩,?_⟩
    · unfold A
      rw [Nat.add_comm,pow_add,mul_assoc]
      exact mul_mem_mul hr ht
    · change g (r*t) = 0
      rw [map_mul,hg,zero_mul]
    · change j (r*t) = _ * j t
      simp only [r,map_mul,map_sum,map_pow,AlgHom.commutes]
  · intro n
    have h := rank_nullity g.toLinearMap (A n) ((hw.pow n).mul hu)
    have he : (A n).map g.toLinearMap =
        (span F (Set.range fun i => g (w i)))^n * U.map g.toLinearMap := by
      unfold A W
      rw [Submodule.map_mul,Submodule.map_pow,map_coords]
    unfold Z
    rw [←hb,←he,dim_map j.toLinearMap hj,dim_map j.toLinearMap hj]
    exact sub_eq_of_eq_add h.symm

end Kap15.Hilbert
