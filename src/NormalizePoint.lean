import QuadIndex

/-!
# Normalizing a point of a diagonal quadric

If the chosen coordinate vanishes, a reflection in a two-coordinate
vector makes it nonzero. The homogeneous formula avoids denominators.
-/

namespace Kap15.Hilbert
variable {F L : Type} [Field F] [Field L] [Algebra F L] [NeZero (2 : F)]

private theorem point_nonzero_at {n : ℕ} (c : Fin n → L) (hc : ∀ i, c i ≠ 0)
    (h₂ : (2 : L) ≠ 0) (h : ¬ Aniso c) (j : Fin n) :
    ∃ y : Fin n → L, y j ≠ 0 ∧ (∑ k, c k * y k ^ 2) = 0 := by
  unfold Aniso at h
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  by_cases hj : x j = 0
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx'
    change x i ≠ 0 at hi
    have hij : i ≠ j := by rintro rfl;exact hi hj
    let d := c i + c j
    let e := 2 * c i * x i
    let y (k : Fin n) := d * x k - (if k = i then e else 0) - (if k = j then e else 0)
    have he : e ≠ 0 := mul_ne_zero (mul_ne_zero h₂ (hc i)) hi
    refine ⟨y,by simp [y,hij.symm,hj,he],?_⟩
    have eq (k : Fin n) : c k * y k ^ 2 = d^2 * (c k * x k ^ 2) +
        (if k = j then c j * e^2 else 0) - (if k = i then c j * e^2 else 0) := by
      by_cases hki : k = i
      · subst k
        simp [y,hij,d,e]
        ring
      by_cases hkj : k = j
      · subst k
        simp [y,hij.symm,hj]
      simp [y,hki,hkj]
      ring
    simp_rw [eq]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hx]
    simp
  exact ⟨x,hj,hx⟩

variable {m : ℕ} {a : Fin (m+3) → F}

theorem normalize_point (ha : Aniso a)
    (h : ¬ Aniso (fun i => algebraMap F L (a i))) :
    ∃ z : Fin (m+3) → L, z (Fin.last (m+2)) = 1 ∧
      ∑ i, algebraMap F L (a i) * z i ^ 2 = 0 := by
  have h₂ : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap F L).injective).mpr (NeZero.ne (2 : F))
  have hc (i : Fin (m+3)) : algebraMap F L (a i) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F L).injective).mpr (anisotropic_coeff_ne_zero a ha i)
  obtain ⟨y,hy,he⟩ := point_nonzero_at _ hc h₂ h (Fin.last (m+2))
  refine ⟨fun i => y i / y (Fin.last (m+2)),div_self hy,?_⟩
  simp only [div_pow,←mul_div_assoc,←Finset.sum_div,he,zero_div]

end Kap15.Hilbert
