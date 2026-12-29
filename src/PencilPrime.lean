import MultiNorm

/-!
# A prime divisor forced by the two polynomial vectors for dimensions 15 and 16

This is an unconditional implication for arbitrary anisotropic a and b
over any infinite field of characteristic different from two. In the
tower application we retain the entire history of the first loss.
-/

namespace Kap15
open MvPolynomial Subform
variable {F : Type} [Field F] {b : Fin 16 → F}

noncomputable def chartWeight (b : Fin 16 → F) : F := (b (Fin.castSucc (Fin.last 14)))⁻¹
noncomputable def chartCoeff (b : Fin 16 → F) (i : Fin 14) : F :=
  chartWeight b * b i.castSucc.castSucc
noncomputable def chartConst (b : Fin 16 → F) : F := chartWeight b * b (Fin.last 15)
noncomputable def chartRatio (b : Fin 16 → F) : Poly14 F := C (chartWeight b) * chartPoly b

theorem chartRatio_gen (b : Fin 16 → F) :
    chartRatio b = gen (chartCoeff b) (chartConst b) :=
  (gen_scale (fun i : Fin 14 => b i.castSucc.castSucc) (b (Fin.last 15)) (chartWeight b)).symm

theorem chartRatio_rad (b : Fin 16 → F) :
    algebraMap (Poly14 F) (Rat14 F) (chartRatio b) = -rad b := by
  rw [chartRatio,map_mul,chart_identity]; rfl

theorem chart_aniso (hb : Aniso b) {m : ℕ} (x : Fin 14 → Rat F m) (r z : Rat F m)
    (h : r^2 + (∑ i, algebraMap F (Rat F m) (chartCoeff b i) * x i ^ 2) +
        algebraMap F (Rat F m) (chartConst b) * z^2 = 0) : x = 0 ∧ z = 0 := by
  let K := Rat F m
  let f := algebraMap F K
  let y : Fin 16 → K := Fin.snoc (Fin.snoc x r) z
  have hk : chartWeight b ≠ 0 := inv_ne_zero (anisotropic_coeff_ne_zero b hb _)
  have hk' : f (chartWeight b) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr hk
  have hx : f (chartWeight b) * f (b (Fin.castSucc (Fin.last 14))) = 1 := by
    rw [← map_mul,chartWeight,inv_mul_cancel₀ (anisotropic_coeff_ne_zero b hb _),map_one]
  have e : y = 0 := by
    apply anisotropic_fractionRing_mvPolynomial m b hb
    change (∑ i : Fin 16, f (b i) * y i^2) = 0
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    simp only [y,Fin.snoc_last,Fin.snoc_castSucc]
    apply mul_left_cancel₀ hk'
    rw [mul_zero,mul_add,mul_add,Finset.mul_sum,← mul_assoc _ (f (b (Fin.castSucc (Fin.last 14)))),
      hx,one_mul]
    simp only [chartCoeff,chartConst,map_mul,mul_assoc] at h
    rw [add_comm _ (r^2)]; exact h
  constructor
  · funext i
    simpa [y] using congrFun e i.castSucc.castSucc
  · simpa only [y,Fin.snoc_last,Pi.zero_apply] using congrFun e (Fin.last 15)

theorem chart_no_square (hb : Aniso b) {m : ℕ} (z : Rat F m) :
    z^2 ≠ -algebraMap F (Rat F m) (chartCoeff b 0) := by
  intro he
  let x : Fin 14 → Rat F m := Pi.single 0 1
  have h := chart_aniso hb x z 0 (by simp [x,Pi.single_apply,he])
  exact one_ne_zero (show (1 : Rat F m) = 0 by simpa [x] using congrFun h.1 0)

theorem chart_no_root (hb : Aniso b) (t r : Rat F 13) :
    r^2 + (view F 13 (gen (chartCoeff b) (chartConst b))).eval t ≠ 0 := by
  intro he
  let x : Fin 14 → Rat F 13 := Fin.cons t (fun i : Fin 13 => algebraMap (Poly F 13) (Rat F 13) (X i))
  apply one_ne_zero (α := Rat F 13)
  refine (chart_aniso hb x r 1 ?_).2
  have hc (v : F) :
      algebraMap (Poly F 13) (Rat F 13) (C v) = algebraMap F (Rat F 13) v := rfl
  rw [Fin.sum_univ_succ]
  simp only [x,Fin.cons_zero,Fin.cons_succ,one_pow,mul_one]
  rw [view_gen] at he
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_finsetSum,gen,map_add,map_sum,map_mul,map_pow,hc] at he
  rw [← he]
  abel

theorem AvoidsNorm.no_descent {d : Poly14 F}
    (h : AvoidsNorm b (algebraMap (Poly14 F) (Rat14 F) d))
    (l : F) (hl : l ≠ 0) (he : ToNorm (chartRatio b) d (C l)) : False := by
  let j := algebraMap (Poly14 F) (Rat14 F)
  obtain ⟨x,y,m,hm,he⟩ := he.map j (IsFractionRing.injective _ _)
  have hrad : j (chartRatio b) = -rad b := chartRatio_rad b
  have hC : j (C l) = algebraMap F (Rat14 F) l := rfl
  rw [hrad,hC] at he
  apply h (x/m) (y/m) l hl
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div,← mul_div_assoc,
    div_eq_iff (pow_ne_zero 2 hm)]
  rw [neg_mul,← sub_eq_add_neg] at he
  exact he

theorem chart_prime [Infinite F] [NeZero (2 : F)] (hb : Aniso b)
    {d : Poly14 F} (hd : d ≠ 0)
    (h : AvoidsNorm b (algebraMap (Poly14 F) (Rat14 F) d)) :
    ∃ p : Poly14 F, Prime p ∧ InertAt p (chartRatio b) ∧ OddAt p d := by
  have hk : chartWeight b ≠ 0 := inv_ne_zero (anisotropic_coeff_ne_zero b hb _)
  have hc (i) : chartCoeff b i ≠ 0 := mul_ne_zero hk (anisotropic_coeff_ne_zero b hb _)
  have hl : chartConst b ≠ 0 := mul_ne_zero hk (anisotropic_coeff_ne_zero b hb _)
  rw [chartRatio_gen]
  rcases norm_or_prime_mv (m := 11) hc hl (chart_no_square hb) (chart_no_root hb) hd with
    ⟨l,hl,h'⟩ | hp
  · rw [← chartRatio_gen] at h'
    exact (h.no_descent l hl h').elim
  · exact hp

/-- A single divisor of the actual multiplier, before any scalar extension
or change of coordinates, with a totally isotropic plane in its residue. -/
theorem pencil_prime [Infinite F] [NeZero (2 : F)] {a : Fin 15 → F}
    (ha : Aniso a) (hb : Aniso b) (U V : Fin 15 → Poly14 F)
    (hU : normPoly a U ≠ 0) (hV : normPoly a V ≠ 0)
    (he : C (b (Fin.castSucc (Fin.last 14))) * normPoly a U =
      chartPoly b * normPoly a V) (ho : dotPoly a U V = 0) :
    ∃ p : Poly14 F, Prime p ∧ InertAt p (chartRatio b) ∧ OddAt p (normPoly a V) ∧
      ReducedPlane p (fun i => C (a i)) := by
  obtain ⟨p,hp,hi,hd⟩ := chart_prime hb hV (pencil_avoids_norm ha hb U V he ho)
  have h₂ : IsUnit (2 : Poly14 F) := by
    simpa only [map_ofNat] using (NeZero.ne (2 : F)).isUnit.map (C : F →+* Poly14 F)
  refine ⟨p,hp,hi,hd,reduced_plane (U := U) (V := V) hp hi hd
    (prime_not_dvd_unit hp h₂) hU hV ?_ ho⟩
  change normPoly a U = chartRatio b * normPoly a V
  rw [chartRatio,chartWeight,mul_assoc,← he,← mul_assoc,← map_mul,
    inv_mul_cancel₀ (anisotropic_coeff_ne_zero b hb _),map_one,one_mul]

/-- The tower witness with the additional prime and its rank-two residue. -/
theorem FirstLoss.has_prime (h : FirstLoss) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (f : K₀ →+* F)
      (b : Fin 16 → F) (U V : Fin 15 → Poly14 F) (p : Poly14 F),
      Reached F f ∧ LargeIndex (coeff f) ∧ Aniso (coeff f) ∧ Aniso b ∧
      MatrixCase (fun i => algebraMap F (Quad b) (coeff f i)) ∧
      normPoly (coeff f) U ≠ 0 ∧ normPoly (coeff f) V ≠ 0 ∧
      C (b (Fin.castSucc (Fin.last 14))) * normPoly (coeff f) U =
        chartPoly b * normPoly (coeff f) V ∧ dotPoly (coeff f) U V = 0 ∧
      Prime p ∧ InertAt p (chartRatio b) ∧ OddAt p (normPoly (coeff f) V) ∧
      ReducedPlane p (fun i => C (coeff f i)) := by
  obtain ⟨F,inst,cz,f,b,hf,hind,ha,hb,mat,U,V,hU,hV,he,ho⟩ := h
  obtain ⟨p,hp,hi,hd,hr⟩ := pencil_prime ha hb U V hU hV he ho
  exact ⟨F,inst,cz,f,b,U,V,p,hf,hind,ha,hb,mat,hU,hV,he,ho,hp,hi,hd,hr⟩

end Kap15
