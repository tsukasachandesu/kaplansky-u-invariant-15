import PairedDifferential

/-! Bilinear Clifford identities on the extended module. -/
namespace Kap15.Hilbert
open Module QuadraticMap
open scoped Pointwise TensorProduct

variable {F L W : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup W] [Module F W] {n : ℕ} {b : Fin n → F} {c : F}
    {p q : Fin n → End F W}

theorem diff_norm
    (hs : ∀ i, p i * q i = algebraMap F (End F W) (c*b i))
    (ht : ∀ i j, i ≠ j → p i * q j + p j * q i = 0) (x : Fin n → L) :
    differential p x * differential q x =
      algebraMap L (End L (L ⊗[F] W)) (algebraMap F L c * ∑ i, algebraMap F L (b i)*x i*x i) := by
  let p' (i) := (p i).baseChange L
  let q' (i) := (q i).baseChange L
  let b' (i) := algebraMap F L (b i)
  have hs' (i) : p' i * q' i = algebraMap L (End L (L ⊗[F] W)) (algebraMap F L c*b' i) := by
    unfold p' q' b'
    rw [← LinearMap.baseChange_mul,hs,bc_scalar,map_mul]
  have h := paired_norm (K := L) (D := End L (L ⊗[F] W)) (P := p') (Q := q') (b := b')
    (c := algebraMap F L c) hs' (paired_bc_anti L ht) x
  rw [weightedSumSquares_apply] at h
  simpa only [smul_eq_mul,mul_assoc,b'] using! h

theorem diff_polar
    (hs : ∀ i, p i * q i = algebraMap F (End F W) (c*b i))
    (ht : ∀ i j, i ≠ j → p i * q j + p j * q i = 0) (x y : Fin n → L) :
    differential p x * differential q y + differential p y * differential q x =
      algebraMap L (End L (L ⊗[F] W))
        (algebraMap F L c * (2 * ∑ i, algebraMap F L (b i)*x i*y i)) := by
  have add (f : Fin n → End F W) :
      differential f (x+y) = differential f x + differential f y := by
    simp [differential,add_smul,Finset.sum_add_distrib]
  let Q (v : Fin n → L) := ∑ i, algebraMap F L (b i)*v i*v i
  have t : 2 * (∑ i, algebraMap F L (b i)*x i*y i) = Q (x+y) - Q x - Q y := by
    unfold Q
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
  rw [t,mul_sub,mul_sub,map_sub,map_sub]
  unfold Q
  rw [← diff_norm hs ht,← diff_norm hs ht,← diff_norm hs ht,add p,add q,add_mul,mul_add,mul_add]
  abel

theorem diff_orth
    (hs : ∀ i, p i * q i = algebraMap F (End F W) (c*b i))
    (ht : ∀ i j, i ≠ j → p i * q j + p j * q i = 0) {x y : Fin n → L}
    (h : (∑ i, algebraMap F L (b i)*x i*y i) = 0) :
    differential p x * differential q y + differential p y * differential q x = 0 := by
  rw [diff_polar hs ht,h,mul_zero,mul_zero,map_zero]

theorem diff_layer {V U : Submodule F L} (f : Fin n → End F W) {y : Fin n → L}
    (hy : ∀ i, y i ∈ V) {z : L ⊗[F] W} (hz : z ∈ layer W U) :
    differential f y z ∈ layer W (V * U) := by
  rw [layer_action,differential,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem_smul (hy i) (layer_baseChange hz (f i))

theorem diff_moves_image {V U : Submodule F L} {x y : Fin n → L}
    (hy : ∀ i, y i ∈ V)
    (h : differential p x * differential q y + differential p y * differential q x = 0)
    {w : L ⊗[F] W} (hw : w ∈ (layer W U).map ((differential q x).restrictScalars F)) :
    differential p y w ∈ (layer W (V * U)).map ((differential p x).restrictScalars F) := by
  obtain ⟨z,hz,rfl⟩ := hw
  refine ⟨-differential q y z,Submodule.neg_mem _ (diff_layer q hy hz),?_⟩
  rw [map_neg]
  have he := DFunLike.congr_fun h z
  change differential p x (differential q y z) + differential p y (differential q x z) = 0 at he
  exact (eq_neg_of_add_eq_zero_right he).symm

end Kap15.Hilbert
