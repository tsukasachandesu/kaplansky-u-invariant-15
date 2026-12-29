import ResidueIndex
import Degree

/-!
# A quarter-dimensional ideal in an algebra carrying two null directions

Right multiplication by each generator is square zero. The second
generator and its partner preserve the first kernel. We apply rank
nullity twice, obtaining an ideal with a left action of the original
algebra. The rank bound for this action also applies to a transported
index certificate.
-/

namespace Kap15.Hilbert
open Module
variable {K D : Type} [Field K] [Ring D] [Algebra K D]

theorem right_partner {u v : D} {s : K} (hs : s ≠ 0)
    (h : u*v + v*u = algebraMap K D s) (x : D) :
    (LinearMap.mulRight K u) ((s⁻¹ • LinearMap.mulRight K v) x) +
      (s⁻¹ • LinearMap.mulRight K v) ((LinearMap.mulRight K u) x) = x := by
  simp only [LinearMap.smul_apply, map_smul, ← smul_add]
  change s⁻¹ • (x*v*u + x*u*v) = x
  rw [add_comm,mul_assoc,mul_assoc,← mul_add,h,← Algebra.commutes,← Algebra.smul_def,
    inv_smul_smul₀ hs]

theorem right_stable {u v : D} (h : u*v + v*u = 0)
    (x : D) (hx : x ∈ LinearMap.ker (LinearMap.mulRight K u)) :
    (LinearMap.mulRight K v) x ∈ LinearMap.ker (LinearMap.mulRight K u) := by
  change x*u = 0 at hx
  change x*v*u = 0
  rw [mul_assoc, eq_neg_of_add_eq_zero_right h, mul_neg, ← mul_assoc, hx, zero_mul, neg_zero]

theorem right_quarter [FiniteDimensional K D] {x y u v : D} {s t : K}
    (hx : x*x = 0) (hy : y*y = 0) (hxy : x*y + y*x = 0) (hxv : x*v + v*x = 0)
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : x*u + u*x = algebraMap K D s)
    (hv : y*v + v*y = algebraMap K D t) :
    ∃ W : Submodule K D, 4 * finrank K W = finrank K D ∧
      ∀ c, ∀ w ∈ W, c * w ∈ W := by
  let P := LinearMap.ker (LinearMap.mulRight K x)
  have hn (w : D) : w * x * x = 0 := by rw [mul_assoc,hx,mul_zero]
  have hp : 2 * finrank K P = finrank K D :=
    ActionRank.half _ _ hn (right_partner hs hu)
  let f : End K P := (LinearMap.mulRight K y).restrict (right_stable hxy)
  let g : End K P := (t⁻¹ • LinearMap.mulRight K v).restrict
    (fun w hw => P.smul_mem _ (right_stable hxv w hw))
  have hf (w : P) : f (f w) = 0 := by
    apply Subtype.ext
    change w.val*y*y = 0
    rw [mul_assoc,hy,mul_zero]
  have hg (w : P) : f (g w) + g (f w) = w := Subtype.ext (right_partner ht hv w)
  have h' := ActionRank.half f g hf hg
  refine ⟨(LinearMap.ker f).map P.subtype,?_,?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    omega
  · intro c z hz
    obtain ⟨w,hw,rfl⟩ := hz
    have hxw : w.val*x = 0 := w.property
    have hyw : w.val*y = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hw)
    let cw : P := ⟨c * w.val,show c*w.val*x = 0 by rw [mul_assoc,hxw,mul_zero]⟩
    refine ⟨cw,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change c*w.val*y = 0
    rw [mul_assoc,hyw,mul_zero]

theorem index_six_rank {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h : IndexBound K 6 D) (hr : finrank K D = 16384)
    (ρ : D →ₐ[K] End K V) : 8192 ∣ finrank K V := by
  induction h with
  | division _ _ =>
    have h₁ := ActionRank.division ρ
    rw [hr] at h₁
    exact dvd_trans (by decide : 8192 ∣ 16384) h₁
  | @matrix R _ _ h _ =>
    have hfin : FiniteDimensional K R := by
      apply Module.finite_of_finrank_pos
      exact lt_of_lt_of_le (by decide : 0 < 4^6) h.dim_le
    have hdim : finrank K R = 4096 := by
      rw [show finrank K (TwoMat R) = 2*2*finrank K R by
        simp [TwoMat, Module.finrank_matrix]] at hr
      omega
    have : Nontrivial R := Module.nontrivial_of_finrank_pos (R := K) (by rw [hdim];decide)
    have : NoZeroDivisors R := h.domain (by rw [hdim];decide)
    have h₁ := ActionRank.matrix ρ
    rw [hdim] at h₁
    exact h₁
  | equiv e _ ih =>
    exact ih (e.toLinearEquiv.finrank_eq.symm.trans hr) (ρ.comp e.symm.toAlgHom)

end Kap15.Hilbert
