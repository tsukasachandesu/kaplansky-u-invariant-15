import H4Open
import QuadricBase

/-! Homogeneous equations on the affine slice detect equations on the cone.
The normalization argument works before we know the cone is a domain. -/
noncomputable section
namespace Kap15.H4Coordinates
open MvPolynomial QuadricCycle.Chart
attribute [local instance] MvPolynomial.gradedAlgebra
variable {F I : Type} [Field F] {m : ℕ}

/-- If a homogeneous polynomial vanishes on the slice, a power of the slicing
linear form times that polynomial vanishes on the cone. -/
theorem slice_saturation [Fintype I] (a l : I → F)
    {p : MvPolynomial I F} {d : ℕ} (hp : p.IsHomogeneous d) (h : p ∈ defining a l) :
    ∃ n : ℕ, (slice l)^n * p ∈ equationIdeal a := by
  let S := Localization.Away (lin a l)
  let π := Ideal.Quotient.mk (equationIdeal a)
  have hz := localized_zero a l hp (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (lin a l)) S (π p)).mp hz
  exact ⟨n,Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul,map_pow]; exact hn)⟩

variable (a : Fin (m+3) → F)

theorem lastSlice : slice (lastForm (F := F) (m := m)) = X (Fin.last (m+2)) := by
  simp [slice,lastForm,Pi.single_apply]

private theorem last_not_dvd (ha : ∀ i, a i ≠ 0) :
    ¬ X (Fin.last (m+2)) ∣ eqn a := by
  let z := (Pi.single 0 1 : Fin (m+3) → F)
  have hz : z (Fin.last (m+2)) = 0 := Pi.single_eq_of_ne (by
    intro h; have := congrArg Fin.val h; simp at this) _
  have he : eval z (eqn a) = a 0 := by
    simp [eqn,z,Pi.single_apply]
  rintro ⟨u,hu⟩
  apply ha 0
  rw [←he,hu,map_mul,eval_X,hz,zero_mul]

private theorem cancel_last (ha : ∀ i, a i ≠ 0) {p : MvPolynomial (Fin (m+3)) F}
    (n : ℕ) (h : X (Fin.last (m+2)) ^ n * p ∈ equationIdeal a) : p ∈ equationIdeal a := by
  unfold equationIdeal at *
  rw [Ideal.mem_span_singleton] at h ⊢
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    obtain ⟨y,hy⟩ := h
    have hx : X (Fin.last (m+2)) ∣ eqn a * y := ⟨_,hy.symm⟩
    obtain ⟨b,rfl⟩ := (X_prime.dvd_or_dvd hx).resolve_left (last_not_dvd a ha)
    rw [mul_left_comm (eqn a)] at hy
    exact ih ⟨b,mul_left_cancel₀ (X_ne_zero (Fin.last (m+2))) hy⟩

theorem homogeneous_kernel (ha : ∀ i, a i ≠ 0)
    {p : MvPolynomial (Fin (m+3)) F} {d : ℕ} (hp : p.IsHomogeneous d)
    (h : p ∈ defining a lastForm) : p ∈ equationIdeal a := by
  obtain ⟨n,hn⟩ := slice_saturation a lastForm hp h
  rw [lastSlice] at hn
  exact cancel_last a ha n hn

variable [Fact (∀ t : ChartFrac F m, t^2 ≠ radicand a + 0*t)]

theorem coneDomain (ha : ∀ i, a i ≠ 0) : IsDomain (Cone a) := by
  have := affineDomain a ha
  apply (Ideal.Quotient.isDomain_iff_prime _).mpr
  apply (equation_homogeneous a).isPrime_of_homogeneous_mem_or_mem
  · exact ne_top_of_le_ne_top (Ideal.Quotient.isDomain_iff_prime (defining a lastForm)
      |>.mp (affineDomain a ha)).ne_top (ideal_le a lastForm)
  rintro p q ⟨d,hp⟩ ⟨e,hq⟩ h
  have h' : Ideal.Quotient.mk (defining a lastForm) (p*q) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (ideal_le a lastForm h)
  rw [map_mul,mul_eq_zero,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem] at h'
  exact h'.imp (homogeneous_kernel a ha (d := d) hp) (homogeneous_kernel a ha (d := e) hq)

#print axioms coneDomain
end Kap15.H4Coordinates
end
