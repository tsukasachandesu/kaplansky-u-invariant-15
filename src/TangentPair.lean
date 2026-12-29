import PairAction

/-! For the weighted form B, the vector g(v) w − g(w) v is orthogonal
to x. Its norm gives pairScalar. -/

namespace Kap15.Hilbert.Spin
open Module
open scoped Pointwise
variable {F L : Type} [Field F] [Field L] [Algebra F L] {n : ℕ}
  {a b : Fin n → F} {c : F}

def form (a : Fin n → F) : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F where
  toFun v :=
    { toFun := fun w => ∑ i, a i * v i * w i
      map_add' := fun w r => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun d w => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  map_add' v w := by
    ext r
    simp [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' d v := by
    apply LinearMap.ext
    intro w
    change (∑ i, a i * (d * v i) * w i) = d * ∑ i, a i * v i * w i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

noncomputable def evalAt (a : Fin n → F) (x : Fin n → L) : (Fin n → F) →ₗ[F] L where
  toFun v := ∑ i, v i • (algebraMap F L (a i) * x i)
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' d v := by simp [mul_smul, Finset.smul_sum]

theorem form_symm (a v w : Fin n → F) : form a v w = form a w v := by
  change (∑ i, a i * v i * w i) = ∑ i, a i * w i * v i
  exact Finset.sum_congr rfl fun i _ => by ring

theorem form_nd (ha : ∀ i, a i ≠ 0) (v : Fin n → F)
    (h : ∀ w, form a v w = 0) : v = 0 := by
  funext i
  have t := h (Pi.single i 1)
  change (∑ j, a j * v j * (Pi.single i (1 : F) : Fin n → F) j) = 0 at t
  rw [Finset.sum_eq_single i] at t
  · simpa [ha i] using t
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji,mul_zero]
  · simp

theorem evalAt_range (ha : ∀ i, a i ≠ 0) (x : Fin n → L) :
    (evalAt a x).range = Submodule.span F (Set.range x) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    change (∑ i, v i • (algebraMap F L (a i) * x i)) ∈ _
    apply Submodule.sum_mem
    intro i _
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i (a i)⁻¹,?_⟩
    change (∑ j, (Pi.single i (a i)⁻¹ : Fin n → F) j • (algebraMap F L (a j) * x j)) = x i
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same,← Algebra.smul_def,inv_smul_smul₀ (ha i)]
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji,zero_smul]
    · simp

noncomputable def tangent (g : (Fin n → F) →ₗ[F] L) (v w : Fin n → F) (i : Fin n) : L :=
  g v * algebraMap F L (w i) - g w * algebraMap F L (v i)

theorem tangent_mem (g : (Fin n → F) →ₗ[F] L) (v w : Fin n → F) (i : Fin n) :
    tangent g v w i ∈ g.range := by
  unfold tangent
  rw [mul_comm,← Algebra.smul_def,mul_comm (g w),← Algebra.smul_def]
  exact sub_mem (g.range.smul_mem _ ⟨v,rfl⟩) (g.range.smul_mem _ ⟨w,rfl⟩)

theorem evalAt_apply (a : Fin n → F) (x : Fin n → L) (v : Fin n → F) :
    evalAt a x v = ∑ i, algebraMap F L (a i*v i)*x i := by
  change (∑ i, v i • (algebraMap F L (a i) * x i)) = _
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def,map_mul]; ring

theorem tangent_x (hc : c ≠ 0) (b : Fin n → F) (x : Fin n → L) (v w : Fin n → F) :
    let g := evalAt (fun i => c*b i) x
    (∑ i, algebraMap F L (b i)*x i*tangent g v w i) = 0 := by
  intro g
  apply mul_left_cancel₀ ((map_ne_zero (algebraMap F L)).mpr hc)
  rw [mul_zero]
  calc
    _ = g v * g w - g w * g v := by
      conv => rhs; lhs; rhs; rw [show g = evalAt (fun i => c*b i) x from rfl,evalAt_apply]
      conv => rhs; rhs; rhs; rw [show g = evalAt (fun i => c*b i) x from rfl,evalAt_apply]
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [tangent,map_mul]; ring
    _ = 0 := sub_eq_zero.mpr (mul_comm _ _)

theorem tangent_dot (b : Fin n → F) (c : F) (g : (Fin n → F) →ₗ[F] L)
    (v w r t : Fin n → F) :
    let B := form (fun i => c*b i)
    algebraMap F L c * (∑ i, algebraMap F L (b i) * tangent g v w i * tangent g r t i) =
      g v * g r * algebraMap F L (B w t) - g v * g t * algebraMap F L (B w r) -
      g w * g r * algebraMap F L (B v t) + g w * g t * algebraMap F L (B v r) := by
  intro B
  have eq (u s : Fin n → F) : B u s = ∑ i, c*b i*u i*s i := rfl
  simp only [eq,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [tangent,map_mul]; ring

theorem tangent_self (b : Fin n → F) (c : F) (g : (Fin n → F) →ₗ[F] L) (v w : Fin n → F) :
    algebraMap F L c * (∑ i, algebraMap F L (b i) * tangent g v w i * tangent g v w i) =
      pairScalar (form (fun i => c*b i)) g v w := by
  rw [tangent_dot,form_symm _ w v,pairScalar]
  ring

theorem tangent_orth (hc : c ≠ 0) (b : Fin n → F) (g : (Fin n → F) →ₗ[F] L)
    (v w r t : Fin n → F) :
    let B := form (fun i => c*b i)
    B v r = 0 → B v t = 0 → B w r = 0 → B w t = 0 →
    (∑ i, algebraMap F L (b i) * tangent g v w i * tangent g r t i) = 0 := by
  intro B hvr hvt hwr hwt
  apply mul_left_cancel₀ ((map_ne_zero (algebraMap F L)).mpr hc)
  rw [tangent_dot]
  change g v * g r * algebraMap F L (B w t) - g v * g t * algebraMap F L (B w r) -
      g w * g r * algebraMap F L (B v t) + g w * g t * algebraMap F L (B v r) = _
  simp [hvr,hvt,hwr,hwt]

end Kap15.Hilbert.Spin
