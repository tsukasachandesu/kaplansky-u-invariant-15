import H4AffinePencil

/-!
# 接超平面での切断

-r + r x₀² + ∑ bᵢ xᵢ² = 0 上で t = x₀ - 1 を取る。
t = 0 での商は斉次二次錐なので、その余次元 1 の類は消える。
-/
noncomputable section
open MvPolynomial
namespace Kap15.H4Coordinates.Cuts.Pencil.Stereo
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
variable {F R : Type} [Field F] [CommRing R] [Algebra F R] {n : ℕ}
  (r : F) (b : Fin n → F)

abbrev coeff := Fin.cons (α := fun _ => F) r b
abbrev Sphere := Model (-r) (coeff r b)
abbrev π := Ideal.Quotient.mkₐ F (Ideal.span {quad (-r) (coeff r b)})
def t : Sphere r b := π r b (X 0) - 1
def y (i : Fin n) : Sphere r b := π r b (X i.succ)

def eqnAt (s : R) (v : Fin n → R) :=
  algebraMap F R r * ((s+1)^2 - 1) + ∑ i, algebraMap F R (b i) * v i ^ 2

theorem map_quad (f : MvPolynomial (Fin n) F →ₐ[F] R) :
    f (quad r b) = algebraMap F R r + ∑ i, algebraMap F R (b i) * f (X i) ^ 2 := by
  simp only [quad,map_add,map_sum,map_mul,map_pow,← algebraMap_eq,AlgHom.commutes]

theorem relation : eqnAt r b (t r b) (y r b) = 0 := by
  have h : π r b (quad (-r) (coeff r b)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_quad,Fin.sum_univ_succ] at h
  simp only [map_neg,coeff,Fin.cons_zero,Fin.cons_succ] at h
  unfold eqnAt t y
  rw [sub_add_cancel]
  linear_combination h

def point (s : R) (v : Fin n → R) (h : eqnAt r b s v = 0) : Sphere r b →ₐ[F] R := by
  let z := Fin.cons (α := fun _ => R) (s+1) v
  refine Ideal.Quotient.liftₐ _ (aeval z) ?_
  change Ideal.span {quad (-r) (coeff r b)} ≤ RingHom.ker (aeval (R := F) z)
  rw [Ideal.span_le,Set.singleton_subset_iff]
  change aeval z (quad (-r) (coeff r b)) = 0
  rw [quad,Fin.sum_univ_succ]
  simp only [map_add,map_neg,map_sum,map_mul,map_pow,aeval_C,aeval_X,z,coeff,Fin.cons_zero,
    Fin.cons_succ]
  unfold eqnAt at h
  linear_combination h

@[simp] theorem point_t (s : R) (v : Fin n → R) (h : eqnAt r b s v = 0) :
    point r b s v h (t r b) = s := by
  rw [t,map_sub,map_one]
  change aeval (R := F) (Fin.cons (α := fun _ => R) (s+1) v) (X 0) - 1 = s
  rw [aeval_X,Fin.cons_zero,add_sub_cancel_right]

@[simp] theorem point_y (s : R) (v : Fin n → R) (h : eqnAt r b s v = 0) (i : Fin n) :
    point r b s v h (y r b i) = v i := by
  change aeval (R := F) (Fin.cons (α := fun _ => R) (s+1) v) (X i.succ) = v i
  rw [aeval_X,Fin.cons_succ]

theorem ext {f g : Sphere r b →ₐ[F] R} (h : f (t r b) = g (t r b))
    (hy : ∀ i, f (y r b i) = g (y r b i)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [t,map_sub,map_sub,map_one,map_one] at h
    exact sub_left_inj.mp h
  | succ i => exact hy i

theorem t_ne_zero [CharZero F] : t r b ≠ 0 := by
  have h : eqnAt r b (-2 : F) 0 = 0 := by simp [eqnAt]; ring_nf; simp
  intro e
  have he := point_t r b (-2 : F) 0 h
  rw [e,map_zero] at he
  norm_num at he

end Kap15.H4Coordinates.Cuts.Pencil.Stereo
end
