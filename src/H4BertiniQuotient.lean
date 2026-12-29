import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Tactic.LinearCombination

/-!
# 一つの方程式の滑らかさ

a f + d f = 1 があれば二乗零の厚化での持ち上げ g を
g(x) - g(f) g(d x) で補正できる。
-/
noncomputable section
namespace H4.LM.Bertini
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]

theorem smooth_quotient (f a : R) (d : Derivation k R R) (eq : a * f + d f = 1) :
    Algebra.Smooth k (R ⧸ Ideal.span {f}) := by
  refine ⟨Algebra.FormallySmooth.of_comp_surjective ?_,
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton f)⟩
  intro B _ _ I hI u
  let q := Ideal.Quotient.mkₐ k I
  let π := Ideal.Quotient.mkₐ k (Ideal.span {f})
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.comp_surjective k R I hI (u.comp π)
  have ev (x : R) : q (g x) = u (π x) := DFunLike.congr_fun hg x
  have hf : q (g f) = 0 := by
    rw [ev,show π f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton f)),map_zero]
  have hgf : g f * g f = 0 := by
    have hm : g f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hf
    have hx := Ideal.mul_mem_mul hm hm
    rwa [← pow_two,hI,Ideal.mem_bot] at hx
  let t : R →ₐ[k] B := {
    toFun x := g x - g f * g (d x)
    map_zero' := by simp
    map_one' := by simp
    map_add' x y := by simp only [map_add]; ring
    map_mul' x y := by
      simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add]
      linear_combination -g (d x) * g (d y) * hgf
    commutes' x := by simp }
  have ht : t f = 0 := by
    change g f - g f * g (d f) = 0
    have e := congrArg g eq
    rw [map_add,map_mul,map_one] at e
    linear_combination -g f * e + g a * hgf
  have le : Ideal.span {f} ≤ RingHom.ker t.toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  refine ⟨Ideal.Quotient.liftₐ _ t (fun _ h => le h),?_⟩
  apply AlgHom.ext
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  change q (g x - g f * g (d x)) = u (π x)
  rw [map_sub,map_mul,hf,zero_mul,sub_zero,ev]

#print axioms smooth_quotient
end H4.LM.Bertini
end
