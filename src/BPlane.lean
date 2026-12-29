import OrthogonalPartner
import Paired
import RightIdeal

/-!
# Plane parity on the sixteen-dimensional quadric

The two maps furnished by the index drop produce a left ideal of
quarter dimension at a totally isotropic two-plane. With an index-six
certificate for the algebra this forces the extension degree to be even.
-/

namespace Kap15.Hilbert
open Module QuadraticMap
open scoped TensorProduct
variable {E K D : Type} [Field E] [Field K] [Ring D] [Algebra E D]

theorem weights_map (b : Fin 16 → E) (f : E →+* K) (i : Fin 15) :
    f (Drop.weights b i) = Drop.weights (fun j => f (b j)) i := by
  cases i using Fin.cases <;> simp [Drop.weights,map_inv₀]

theorem frame_map {b : Fin 16 → E} (hf : Index.Frame (A := D) (Drop.weights b))
    {A : Type} [Ring A] [Algebra K A] (f : E →+* K) (j : D →+* A)
    (hj : ∀ r, j (algebraMap E D r) = algebraMap K A (f r)) :
    Index.Frame (A := A) (Drop.weights (fun i => f (b i))) := by
  obtain ⟨g,hs,ht⟩ := hf
  refine ⟨fun i => j (g i),?_,?_⟩
  · intro i
    rw [← map_mul,hs,hj,weights_map]
  · intro i l h
    rw [← map_mul,← map_mul,ht _ _ h,map_neg]

set_option maxHeartbeats 850000 in
theorem quarter_b [NeZero (2 : E)] [FiniteDimensional E D] {b : Fin 16 → E}
    (hb : ∀ i, b i ≠ 0) (hf : Index.Frame (A := D) (Drop.weights b))
    {x y : Fin 16 → E} (li : LinearIndependent E ![x,y])
    (hx : (∑ i, b i * x i ^ 2) = 0) (hy : (∑ i, b i * y i ^ 2) = 0)
    (hxy : (∑ i, b i * x i * y i) = 0) :
    ∃ W : Submodule E D, 4 * finrank E W = finrank E D ∧ ∀ c, ∀ w ∈ W, c*w ∈ W := by
  let : Invertible (2 : E) := invertibleOfNonzero (NeZero.ne _)
  let q := weightedSumSquares E b
  have hx' : q x = 0 := by simpa only [q,weightedSumSquares_apply,smul_eq_mul,pow_two] using hx
  have hy' : q y = 0 := by simpa only [q,weightedSumSquares_apply,smul_eq_mul,pow_two] using hy
  have hxy' : polar q x y = 0 := by
    rw [show (0 : E) = 2 * ∑ i, b i*x i*y i by rw [hxy,mul_zero]]
    simp only [q,polar,weightedSumSquares_apply,smul_eq_mul,Pi.add_apply,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨z,u,v,hz,hzx,hzy,hzu,hzv,hu,hv,hxv⟩ := orthogonal_partners q
    (diagonal_nondegenerate b hb) (by rw [Module.finrank_pi,Fintype.card_fin];decide) li
  obtain ⟨c,hc,P,Q,hs,ht,hp,hq⟩ := gamma_pair hb hf
  have hp' := paired_norm hs hp
  have hq' := paired_norm ht hq
  have hanti := pair_anti hp' hq' hzx hzy
  have hanti' := pair_anti hp' hq' hzx hzv
  rw [show polar (weightedSumSquares E b) x y = 0 from hxy',mul_zero,neg_zero,zero_mul,map_zero] at hanti
  rw [show polar (weightedSumSquares E b) x v = 0 from hxv,mul_zero,neg_zero,zero_mul,map_zero] at hanti'
  exact right_quarter (pair_nil hp' hq' hzx hx') (pair_nil hp' hq' hzy hy') hanti hanti'
    (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc hu)) (mul_ne_zero hc hz))
    (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc hv)) (mul_ne_zero hc hz))
    (pair_anti hp' hq' hzx hzu) (pair_anti hp' hq' hzy hzv)

set_option maxHeartbeats 850000 in
theorem b_plane_degree [NeZero (2 : E)] {b : Fin 16 → E} (hb : ∀ i, b i ≠ 0)
    (hind : IndexBound E 6 D) (hr : finrank E D = 16384)
    (hf : Index.Frame (A := D) (Drop.weights b))
    (K : Type) [Field K] [Algebra E K] [FiniteDimensional E K] (x y : Fin 16 → K)
    (li : LinearIndependent K ![x,y])
    (hx : (∑ i, algebraMap E K (b i)*x i^2) = 0)
    (hy : (∑ i, algebraMap E K (b i)*y i^2) = 0)
    (hxy : (∑ i, algebraMap E K (b i)*x i*y i) = 0) :
    2 ∣ finrank E K := by
  let f := algebraMap E K
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) f.injective
  have : Module.Finite E D := Module.finite_of_finrank_pos (by rw [hr];decide)
  let A := K ⊗[E] D
  let j : D →ₐ[E] A := Algebra.TensorProduct.includeRight
  have hj (s : E) : j (algebraMap E D s) = algebraMap K A (f s) := by
    rw [j.commutes,← IsScalarTower.algebraMap_apply E K A]
  have hr' : finrank K A = 16384 := by unfold A; rw [Module.finrank_baseChange,hr]
  have hb' i : f (b i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (hb i)
  have hf' := frame_map hf f j.toRingHom hj
  obtain ⟨W,hw,hs⟩ := quarter_b hb' hf' li hx hy hxy
  let W' := W.restrictScalars E
  let ρ := ActionRank.restrict ((Algebra.lmul E A).comp j) W'
    (fun d z hz => hs (j d) z hz)
  have : Module.Finite E A := Module.Finite.trans K A
  have hd : finrank E W' = finrank E K * 4096 := by
    change finrank E W = _
    have h₀ : finrank K W = 4096 := by omega
    rw [← Module.finrank_mul_finrank E K W,h₀]
  have hrank := index_six_rank hind hr ρ
  rw [hd] at hrank
  omega

end Kap15.Hilbert
