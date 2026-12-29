import H4NineReduction
import H4NonsquareFiber
import H4RationalSquare
import PolynomialStep

/-!
# 切片を一変数ずつ関数体に移す

Karpenko, Algebraic-geometric invariants of quadratic forms, Lemma 6.2.
元の非零類を排除するには、実際の一般ファイバーだけを扱えばよい。
各段で異方性を保ち、定数項に基礎体の任意の非零元を掛けても非平方となる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
namespace Kap15.H4Coordinates.Cuts.Pencil
open H4.Generic.Cycles
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] {n : ℕ}

abbrev genericConstant (c a : K) : FractionRing K[X] :=
  algebraMap K[X] (FractionRing K[X]) (C c + C a * X ^ 2)

abbrev genericTail (b : Fin (n+6) → K) : Fin (n+5) → FractionRing K[X] :=
  algebraMap K[X] (FractionRing K[X]) ∘ C ∘ tail b

/-- The section is a subform after purely transcendental extension. -/
theorem section_aniso (c : K) (b : Fin (n+6) → K) (h : Aniso (Stereo.coeff c b)) :
    Aniso (Stereo.coeff (genericConstant c (b 0)) (genericTail b)) := by
  let L := FractionRing K[X]
  let ι := algebraMap K[X] L
  have hL := anisotropic_fractionRing (F:=L) (C ∘ Stereo.coeff c b)
    (anisotropic_polynomial _ h)
  intro x hx
  let y := Fin.cons (α := fun _ => L) (x 0)
    (Fin.cons (α := fun _ => L) (ι X * x 0) (x ∘ Fin.succ))
  have hy : y = 0 := by
    apply hL
    rw [Fin.sum_univ_succ] at hx
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [y,Fin.cons_zero,Fin.cons_succ,Function.comp_apply,Stereo.coeff,
      genericConstant,genericTail,tail,ι,L,map_add,map_mul,map_pow] at hx ⊢
    linear_combination hx
  ext i
  cases i using Fin.cases with
  | zero => simpa only [y,Fin.cons_zero,Pi.zero_apply] using congrFun hy 0
  | succ i => simpa only [y,Fin.cons_succ,Function.comp_apply,Pi.zero_apply] using
      congrFun hy i.succ.succ

variable [CharZero K]

theorem section_bad {m : ℤ} (c : K) (b : Fin (n+6) → K)
    (h : Aniso (Stereo.coeff c b)) (bad : ¬ AffineTwoZeroAt m (Spec (.of (Model c b)))) :
    let d := genericConstant c (b 0)
    let w := genericTail b
    Aniso (Stereo.coeff d w) ∧ ¬ IsSquare (d * ∏ i, w i) ∧
      ¬ IsSquare (-(d * ∏ i, w i)) ∧ ¬ AffineTwoZeroAt m (Spec (.of (Model d w))) := by
  have hc : c ≠ 0 := by simpa [Stereo.coeff] using anisotropic_coeff_ne_zero _ h 0
  have hb : ∀ i, b i ≠ 0 := fun i => by
    simpa [Stereo.coeff] using anisotropic_coeff_ne_zero _ h i.succ
  refine ⟨section_aniso c b h,fiber_det c hc b hb,?_,fun hg => bad (reduce_one c b hb hg)⟩
  let ι := algebraMap K[X] (FractionRing K[X])
  change ¬ IsSquare (-(ι _ * ∏ i, ι (C (tail b i))))
  rw [← map_prod,← map_prod,← mul_neg,← map_neg,← map_neg]
  exact nonsquare_scaled c (b 0) _ hc (hb 0)
    (neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hb i.succ))

#print axioms section_aniso
#print axioms section_bad
end Kap15.H4Coordinates.Cuts.Pencil
end
