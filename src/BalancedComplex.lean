import FoldTail
import PairedDifferential

/-!
# The index-64 complex on the even quadric
After restricting to a section of growth at most three, the balance
hypothesis gives the remaining factor of two on the polynomial tail.
-/

namespace Kap15.Hilbert
open Module Index Filter
open scoped Pointwise TensorProduct
variable {F L D : Type} [Field F] [Field L] [Algebra F L] [Ring D] [Algebra F D]
    {b : Fin 16 → F}

theorem right_scalar {s : F} {u v : D} (h : u * v = algebraMap F D s) :
    LinearMap.mulRight F v * LinearMap.mulRight F u = algebraMap F (End F D) s := by
  apply LinearMap.ext
  intro z
  change z*u*v = s • z
  rw [mul_assoc,h,← Algebra.commutes,← Algebra.smul_def]

theorem right_pair_anti {u v w z : D} (h : u * v + w * z = 0) :
    LinearMap.mulRight F z * LinearMap.mulRight F w +
      LinearMap.mulRight F v * LinearMap.mulRight F u = 0 := by
  apply LinearMap.ext
  intro r
  change r*w*z + r*u*v = 0
  rw [add_comm,mul_assoc,mul_assoc,← mul_add,h,mul_zero]

theorem right_central (r s : D) :
    Algebra.lsmul F F D r * LinearMap.mulRight F s =
      LinearMap.mulRight F s * Algebra.lsmul F F D r := by
  apply LinearMap.ext
  intro v
  exact (mul_assoc r v s).symm

set_option maxHeartbeats 900000 in
theorem balanced_complex [NeZero (2 : F)] [Nontrivial D]
    (hb : ∀ i, b i ≠ 0) (hi : IndexBound F 6 D) (hr : finrank F D = 16384)
    (hf : Frame (A := D) (Drop.weights b)) (x : Fin 16 → L)
    (hx : (∑ i, algebraMap F L (b i) * x i ^ 2) = 0) (hbal : Balanced F L b x) :
    Nonempty (TailComplex 2 (Submodule.span F (Set.range x))) := by
  have : FiniteDimensional F D := Module.finite_of_finrank_pos (by rw [hr]; decide)
  obtain ⟨c,hc,P,Q,hP,hQ,hP',hQ'⟩ := gamma_pair hb hf
  let p i := LinearMap.mulRight F (Q i)
  let q i := LinearMap.mulRight F (P i)
  let V := Submodule.span F (Set.range x)
  have hv : V.FG := Submodule.fg_span (Set.finite_range x)
  have hp (i) : p i * q i = algebraMap F (End F D) (c*b i) := right_scalar (hP i)
  have hq (i) : q i * p i = algebraMap F (End F D) (c*b i) := right_scalar (hQ i)
  have hp' (i j) (hne : i ≠ j) : p i*q j + p j*q i = 0 := right_pair_anti (F := F) (hP' i j hne)
  have hq' (i j) (hne : i ≠ j) : q i*p j + q j*p i = 0 := right_pair_anti (F := F) (hQ' i j hne)
  refine fold_tail (layer D) (differential p x) (differential q x)
    (layer_fg D) (fun U hu => (layer_dim D U hu).trans (by rw [hr])) (layer_action D _)
    ?_ (paired_diff_image hq hq' x hx) (paired_diff_image hp hp' x hx)
    (paired_diff_kernel hc hb hp hp' x) (paired_diff_kernel hc hb hq hq' x) hv
  intro U hu hdeg
  filter_upwards [hbal D c hc p q hp hq hp' hq' U hu hdeg] with m hm
  have hd := differential_index_six (p := p) hi hr (Algebra.lsmul F F D)
    (fun r i => right_central (F := F) r (Q i)) x (V^m*U) ((hv.pow m).mul hu)
  rw [← hm,← two_mul,show (16384 : ℕ) = 2*8192 from rfl]
  exact Nat.mul_dvd_mul_left 2 hd

end Kap15.Hilbert
