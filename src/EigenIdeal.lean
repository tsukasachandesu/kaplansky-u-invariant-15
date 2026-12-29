import SplitEigenspace

/-!
# The half of a left ideal selected by a right eigenvalue
-/
namespace Kap15.Block
open Module

variable {E A : Type} [Field E] [NeZero (2 : E)] [Ring A] [Algebra E A]
    [FiniteDimensional E A] {W : Submodule E A} {s : A} {r : E} {J : End E A}

theorem eigen_ideal (hr : r ≠ 0) (hs : s*s = algebraMap E A (r*r))
    (hl : ∀ c, ∀ w ∈ W, c*w ∈ W) (hS : ∀ w ∈ W, w*s ∈ W)
    (hJ : ∀ w ∈ W, J w ∈ W) (hi : Function.Injective J)
    (ha : ∀ w, J w * s = -J (w * s)) :
    ∃ U : Submodule E A, 2 * finrank E U = finrank E W ∧
      ∀ c, ∀ w ∈ U, c*w ∈ U := by
  let S : End E W := (LinearMap.mulRight E s).restrict hS
  let J' : End E W := J.restrict hJ
  have hf (w : W) : S (S w) = (r*r) • w := by
    apply Subtype.ext
    change w.val * s * s = (r*r) • w.val
    rw [mul_assoc,hs,←Algebra.commutes,←Algebra.smul_def]
  have hj : Function.Injective J' := fun x y e => Subtype.ext (hi (congrArg Subtype.val e))
  have hg (w : W) : S (J' w) = -J' (S w) := Subtype.ext (ha w)
  refine ⟨(signedKer S r).map W.subtype,?_,?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    exact signed_half hr hf hj hg
  · rintro c _ ⟨w,hw,rfl⟩
    refine ⟨⟨c*w.val,hl c w w.property⟩,mem_signed.mpr (Subtype.ext ?_),rfl⟩
    have he : w.val * s = r • w.val := congrArg Subtype.val (mem_signed.mp hw)
    change c * w.val * s = r • (c * w.val)
    rw [mul_assoc,he,Algebra.mul_smul_comm]

end Kap15.Block
#print axioms Kap15.Block.eigen_ideal
