import DeterminantFrame

/-!
# A first-loss multiplier cannot be reduced to one variable by norms

The parameter is the first coordinate in a diagonal affine chart. The
statement is uniform in the ordered coefficients, so that any chosen
coordinate may be used first after renumbering.
-/

namespace Kap15
open Subform Index
variable {F : Type} [Field F] {a : Fin 15 → F} {b : Fin 16 → F}

noncomputable def residualPoly (b : Fin 16 → F) : Polynomial F :=
  Polynomial.C (chartCoeff b 0) * Polynomial.X^2 + Polynomial.C (chartConst b)

theorem chartCoeff_ne (hb : Aniso b) (i : Fin 14) : chartCoeff b i ≠ 0 :=
  mul_ne_zero (inv_ne_zero (anisotropic_coeff_ne_zero b hb _)) (anisotropic_coeff_ne_zero b hb _)

theorem residual_deg (hb : Aniso b) : (residualPoly b).natDegree = 2 := by
  unfold residualPoly
  have hdeg : (Polynomial.C (chartCoeff b 0) * Polynomial.X^2).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul (chartCoeff_ne hb 0)]; simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg];simp),hdeg]

theorem residual_irr (hb : Aniso b) : Irreducible (residualPoly b) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [residual_deg hb]; decide)
  intro t ht
  have he : chartCoeff b 0 * t^2 + chartConst b = 0 := by
    simpa [Polynomial.IsRoot,residualPoly] using ht
  let f := algebraMap F (Subform.Rat F 0)
  let x : Fin 14 → Subform.Rat F 0 := Pi.single 0 (f t)
  have hx := chart_aniso hb x 0 1 (by
    simpa [x,Pi.single_apply,f] using congrArg f he)
  exact one_ne_zero hx.2

noncomputable def restCoeff (b : Fin 16 → F) (i : Fin 13) : RatFunc F :=
  algebraMap F (RatFunc F) (chartCoeff b i.succ)

theorem first_parameter (b : Fin 16 → F) :
    fracMvPolySuccEquiv 13 F (-rad b) =
      algebraMap (Subform.Poly (RatFunc F) 13) (Subform.Rat (RatFunc F) 13)
        (gen (restCoeff b) (algebraMap (Polynomial F) (RatFunc F) (residualPoly b))) := by
  let K := RatFunc F
  let L := Subform.Rat K 13
  let S := Subform.Poly K 13
  let R := Poly14 F
  let e := fracMvPolySuccEquiv 13 F
  have hgen {H : Type} [Field H] {m : ℕ} (d : Fin m → H) (c : H) :
      algebraMap (Subform.Poly H m) (Subform.Rat H m) (gen d c) =
       algebraMap H (Subform.Rat H m) c + ∑ i, algebraMap H (Subform.Rat H m) (d i) *
         algebraMap (Subform.Poly H m) (Subform.Rat H m) (MvPolynomial.X i)^2 := by
    simp only [gen,map_add,map_mul,map_pow,map_sum]
    rfl
  have ht (i : Fin 13) :
      e (algebraMap F (Rat14 F) (chartCoeff b i.succ) *
        algebraMap R (Rat14 F) (MvPolynomial.X i.succ)^2) =
      algebraMap K L (restCoeff b i) * algebraMap S L (MvPolynomial.X i)^2 := by
    rw [map_mul,map_pow,e.commutes,fracMvPolySuccEquiv_X_succ]
    rfl
  rw [← chartRatio_rad,chartRatio_gen]
  rw [hgen,hgen,Fin.sum_univ_succ]
  rw [map_add e,map_add e,map_sum e,e.commutes,map_mul e,map_pow e,e.commutes,
    fracMvPolySuccEquiv_X_zero]
  rw [Finset.sum_congr rfl (fun i _ => ht i)]
  have hs (c : F) : algebraMap K L (algebraMap (Polynomial F) K (Polynomial.C c)) =
      algebraMap F L c := by rw [RatFunc.algebraMap_C]; rfl
  simp only [residualPoly,map_add,map_mul,map_pow,RatFunc.algebraMap_X]
  rw [hs,hs]
  ac_rfl

/-- A norm multiple of d cannot be a nonzero function of the chosen
parameter. -/
def AvoidsOne (b : Fin 16 → F) (d : Rat14 F) : Prop :=
  ∀ (x y : Rat14 F) (l : RatFunc F), l ≠ 0 →
    fracMvPolySuccEquiv 13 F (d * (y^2 - rad b * x^2)) ≠
      algebraMap (RatFunc F) (Subform.Rat (RatFunc F) 13) l

theorem aniso_parameter (ha : Aniso a) :
    Aniso (fun i => algebraMap F (RatFunc F) (a i)) := by
  have h := anisotropic_fractionRing (F := RatFunc F)
    (fun i => Polynomial.C (a i)) (anisotropic_polynomial a ha)
  simp only [RatFunc.algebraMap_C] at h
  exact h

theorem plane_avoids_one [Infinite F] [NeZero (2 : F)] (ha : Aniso a) (hi : LargeIndex a)
    (hb : Aniso b) (u v : Fin 15 → Rat14 F)
    (hu : Q (fun i => algebraMap F (Rat14 F) (a i)) u =
      -rad b * Q (fun i => algebraMap F (Rat14 F) (a i)) v)
    (ho : B (fun i => algebraMap F (Rat14 F) (a i)) u v = 0) :
    AvoidsOne b (Q (fun i => algebraMap F (Rat14 F) (a i)) v) := by
  let K := RatFunc F
  let L := Subform.Rat K 13
  let e := fracMvPolySuccEquiv 13 F
  let f := algebraMap F K
  let j := algebraMap K L
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) f.injective
  have : Infinite K := Infinite.of_injective _ f.injective
  have he (c : F) : e (algebraMap F (Rat14 F) c) = j (f c) := e.commutes c
  have eu := congrArg e hu
  have eo := congrArg e ho
  have em : ∀ t, e (Q (fun i => algebraMap F (Rat14 F) (a i)) t) =
      Q (fun i => j (f (a i))) (fun i => e (t i)) := by
    intro t
    simp only [Q,map_sum,map_mul,map_pow,he]
  rw [em,map_mul,em] at eu
  have eo' : B (fun i => j (f (a i))) (fun i => e (u i)) (fun i => e (v i)) = 0 := by
    simpa only [B,map_sum,map_mul,he,map_zero] using eo
  intro x y l hl hn
  rw [sub_eq_add_neg,← neg_mul,map_mul,map_add,map_mul,map_pow,map_pow,em] at hn
  obtain ⟨t,w,ht,hw,hw'⟩ := plane_full (F := K) (a := fun i => f (a i)) (aniso_parameter ha)
    (restCoeff b) (algebraMap (Polynomial F) K (residualPoly b)) l (first_parameter b)
    (fun i => e (u i)) (fun i => e (v i)) eu eo' (e x) (e y) hn
  let β : Fin 14 → F := Fin.cons 1 (fun i => chartCoeff b i.succ)
  have hβ (i) : β i ≠ 0 := by
    cases i using Fin.cases with
    | zero => simp [β]
    | succ i => simpa [β] using chartCoeff_ne hb i.succ
  have heq : (Fin.cons 1 (restCoeff b) : Fin 14 → K) = fun i => f (β i) := by
    funext i
    cases i using Fin.cases
    · simp [β]
    · rfl
  rw [heq] at hw
  exact no_full_frame (anisotropic_coeff_ne_zero a ha) hi hβ
    (residual_irr hb) (residual_deg hb) hl ht hw hw'

theorem pencil_avoids_one [Infinite F] [NeZero (2 : F)]
    (ha : Aniso a) (hi : LargeIndex a) (hb : Aniso b) (U V : Fin 15 → Poly14 F)
    (he : MvPolynomial.C (b (Fin.castSucc (Fin.last 14))) * normPoly a U =
      chartPoly b * normPoly a V) (ho : dotPoly a U V = 0) :
    AvoidsOne b (algebraMap (Poly14 F) (Rat14 F) (normPoly a V)) := by
  let j := algebraMap (Poly14 F) (Rat14 F)
  let A := fun i => algebraMap F (Rat14 F) (a i)
  let u := fun i => j (U i)
  let v := fun i => j (V i)
  have hu : Q A u = j (normPoly a U) :=
    (Qmap j (fun i => MvPolynomial.C (a i)) U).symm
  have hv : Q A v = j (normPoly a V) :=
    (Qmap j (fun i => MvPolynomial.C (a i)) V).symm
  have he' : normPoly a U = chartRatio b * normPoly a V := by
    rw [chartRatio,chartWeight,mul_assoc,← he,← mul_assoc,← map_mul,
      inv_mul_cancel₀ (anisotropic_coeff_ne_zero b hb _),map_one,one_mul]
  have hp : Q A u = -rad b * Q A v := by
    rw [hu,hv,he',map_mul,show j (chartRatio b) = -rad b from chartRatio_rad b]
  have ho' : B A u v = 0 :=
    (Bmap j (fun i => MvPolynomial.C (a i)) U V).symm.trans ((congrArg j ho).trans (map_zero j))
  rw [← hv]
  exact plane_avoids_one ha hi hb u v hp ho'

/-- First loss implies the one-parameter obstruction for this pencil. -/
theorem FirstLoss.one_parameter_obstruction (h : FirstLoss) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (f : K₀ →+* F)
      (b : Fin 16 → F) (U V : Fin 15 → Poly14 F),
      Reached F f ∧ LargeIndex (coeff f) ∧ Aniso (coeff f) ∧ Aniso b ∧
      MatrixCase (fun i => algebraMap F (Quad b) (coeff f i)) ∧
      normPoly (coeff f) U ≠ 0 ∧ normPoly (coeff f) V ≠ 0 ∧
      MvPolynomial.C (b (Fin.castSucc (Fin.last 14))) * normPoly (coeff f) U =
        chartPoly b * normPoly (coeff f) V ∧ dotPoly (coeff f) U V = 0 ∧
      AvoidsOne b (algebraMap (Poly14 F) (Rat14 F) (normPoly (coeff f) V)) := by
  obtain ⟨F,inst,cz,f,b,hf,hind,ha,hb,mat,U,V,hU,hV,he,ho⟩ := h
  exact ⟨F,inst,cz,f,b,U,V,hf,hind,ha,hb,mat,hU,hV,he,ho,
    pencil_avoids_one ha hind hb U V he ho⟩

end Kap15
