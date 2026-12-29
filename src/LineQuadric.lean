import LineBounds
import LineKernel
import LineDegree
import PencilPrime

/-!
# A polynomial vector on the line with no common prime factor
-/

namespace Kap15.Line
open Subform Polynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {b : Fin 16 → F} {x d : Fin 15 → L}

noncomputable def diag (b : Fin 16 → F) : Fin 15 → F :=
  Fin.snoc (α := fun _ => F) (chartCoeff b) 1

abbrev OnLine (b : Fin 16 → F) (x d : Fin 15 → L) :=
  Generic (diag b) (-chartConst b) x d

theorem diag_ne (hb : Aniso b) (i : Fin 15) : diag b i ≠ 0 := by
  have hk : chartWeight b ≠ 0 := inv_ne_zero (anisotropic_coeff_ne_zero b hb _)
  induction i using Fin.lastCases with
  | last => rw [diag,Fin.snoc_last]; exact one_ne_zero
  | cast i =>
    rw [diag,Fin.snoc_castSucc,chartCoeff]
    exact mul_ne_zero hk (anisotropic_coeff_ne_zero b hb _)

theorem const_ne (hb : Aniso b) : -chartConst b ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (anisotropic_coeff_ne_zero b hb _))
    (anisotropic_coeff_ne_zero b hb _))

theorem diag_eval (b : Fin 16 → F) (x : Fin 15 → L) :
    Q (fun i => algebraMap F L (diag b i)) x =
      MvPolynomial.aeval (front x) (gen (chartCoeff b) 0) + (x (Fin.last 14)) ^ 2 := by
  rw [Q,Fin.sum_univ_castSucc]
  simp only [diag,Fin.snoc_castSucc,Fin.snoc_last,gen,map_sum,map_mul,map_pow,
    MvPolynomial.aeval_C,MvPolynomial.aeval_X,map_zero,map_one,zero_add,one_mul,front]

theorem at_point [NeZero (2 : L)] (g : OnLine b x d) (t : L) :
    (pt x d t (Fin.last 14))^2 = -MvPolynomial.aeval (front (pt x d t)) (chartRatio b) := by
  have he := g.on_quadric t
  rw [diag_eval,map_neg] at he
  rw [chartRatio_gen]
  simp only [gen,map_add,MvPolynomial.aeval_C,map_zero,zero_add] at he ⊢
  linear_combination he

theorem last_ne [NeZero (2 : L)] (g : OnLine b x d) (hb : Aniso b) :
    d (Fin.last 14) ≠ 0 := by
  have hd := independent (g.infinity (diag_ne hb))
  have h := g.ray
  rw [diag_eval] at h
  intro hz
  rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  have he : gen (chartCoeff b) 0 = 0 := hd (h.trans (map_zero _).symm)
  have hn := congrArg (MvPolynomial.eval (Pi.single 0 (1:F) : Fin 14 → F)) he
  have hc : chartCoeff b 0 ≠ 0 := mul_ne_zero (inv_ne_zero (anisotropic_coeff_ne_zero b hb _))
    (anisotropic_coeff_ne_zero b hb _)
  exact hc (by simpa [gen,Pi.single_apply] using hn)

theorem map_lin {K : Type} [Field K] [Algebra F K] (f : L →ₐ[F] K) (j : L[X] →+* K)
    (hj : ∀ t, j (C t) = f t) (x d : Fin 15 → L) (i : Fin 15) :
    j (lin (x i) (d i)) = pt (f ∘ x) (f ∘ d) (j X) i := by
  simp only [lin,map_add,map_mul,hj,pt,Function.comp_apply]
  ring

theorem map_restrict {K : Type} [Field K] [Algebra F K] (f : L →ₐ[F] K) (j : L[X] →+* K)
    (hj : ∀ t, j (C t) = f t) (x d : Fin 15 → L) (p : Poly14 F) :
    j (restrict F (front x) (front d) p) =
      MvPolynomial.aeval (front (pt (f ∘ x) (f ∘ d) (j X))) p := by
  have he : j.comp (restrict F (front x) (front d)) =
      (MvPolynomial.aeval (front (pt (f ∘ x) (f ∘ d) (j X)))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,restrict_C,hj,f.commutes]
      exact (MvPolynomial.aeval_C _ _).symm
    · intro i
      rw [RingHom.comp_apply,restrict_X]
      change j (lin (x i.castSucc) (d i.castSucc)) =
        MvPolynomial.aeval (front (pt (f ∘ x) (f ∘ d) (j X))) (MvPolynomial.X i : Poly14 F)
      rw [MvPolynomial.aeval_X]
      exact map_lin f j hj x d i.castSucc
  exact DFunLike.congr_fun he p

noncomputable def sol (x d : Fin 15 → L) (U V : Fin 15 → Poly14 F) (i : Fin 15) : L[X] :=
  restrict F (front x) (front d) (U i) +
    lin (x (Fin.last 14)) (d (Fin.last 14)) * restrict F (front x) (front d) (V i)

theorem square_restrict [Infinite L] [NeZero (2 : L)] (g : OnLine b x d) :
    (lin (x (Fin.last 14)) (d (Fin.last 14))) ^ 2 =
      -restrict F (front x) (front d) (chartRatio b) := by
  apply Polynomial.funext
  intro t
  let f := AlgHom.id F L
  let j := evalRingHom t
  have hj (v : L) : j (C v) = f v := eval_C
  change j _ = j _
  rw [map_pow,map_neg,map_lin f j hj x d,map_restrict f j hj]
  exact at_point (g.map f) _

theorem primitive [NeZero (2 : L)] (g : OnLine b x d) (hb : Aniso b)
    {U V : Fin 15 → Poly14 F} (hc : Clean (chartRatio b) U V) (p : L[X]) (hp : Irreducible p) :
    ∃ i, ¬ p ∣ sol x d U V i := by
  let : Fact (Irreducible p) := ⟨hp⟩
  let K := AdjoinRoot p
  let f := IsScalarTower.toAlgHom F L K
  haveI : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) (algebraMap L K).injective
  let j := AdjoinRoot.mk p
  have hj (v : L) : j (C v) = f v := AdjoinRoot.mk_C v
  have g' := g.map f
  obtain ⟨i,hi⟩ := clean_nonzero (g'.finite (diag_ne hb) (const_ne hb) (j X)) hc
    (at_point g' (j X))
  refine ⟨i,fun h => hi ?_⟩
  have hz : j (sol x d U V i) = 0 := AdjoinRoot.mk_eq_zero.mpr h
  rw [sol,map_add,map_mul,map_restrict f j hj,map_restrict f j hj,map_lin f j hj x d] at hz
  exact hz

end Kap15.Line
