import SectionMotion

/-! Polynomial presentations of the coordinate rings of the linear sections. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial
open scoped Pointwise

variable {F α β σ : Type} [Field F]

abbrev RingOf (p : MvPolynomial α F) := MvPolynomial α F ⧸ Ideal.span {p}

def quot (p : MvPolynomial α F) : MvPolynomial α F →ₐ[F] RingOf p :=
  Ideal.Quotient.mkₐ F _

theorem surj (p : MvPolynomial α F) : Function.Surjective (quot p) :=
  Ideal.Quotient.mkₐ_surjective F _

theorem eq_zero (p z : MvPolynomial α F) : quot p z = 0 ↔ p ∣ z :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

@[simp] theorem rel (p : MvPolynomial α F) : quot p p = 0 := (eq_zero p p).mpr dvd_rfl

def desc {A : Type} [CommRing A] [Algebra F A] {p : MvPolynomial α F}
    (f : MvPolynomial α F →ₐ[F] A) (h : f p = 0) : RingOf p →ₐ[F] A :=
  Ideal.Quotient.liftₐ _ f (by
    intro z hz
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul,h,zero_mul])

@[simp] theorem desc_quot {A : Type} [CommRing A] [Algebra F A] {p : MvPolynomial α F}
    (f : MvPolynomial α F →ₐ[F] A) (h : f p = 0) (z : MvPolynomial α F) :
    desc f h (quot p z) = f z := rfl

def res {p : MvPolynomial α F} {q : MvPolynomial β F}
    (f : MvPolynomial α F →ₐ[F] MvPolynomial β F) (h : f p = q) : RingOf p →ₐ[F] RingOf q :=
  desc ((quot q).comp f) (by rw [AlgHom.comp_apply,h,rel])

@[simp] theorem res_quot {p : MvPolynomial α F} {q : MvPolynomial β F}
    (f : MvPolynomial α F →ₐ[F] MvPolynomial β F) (h : f p = q) (z : MvPolynomial α F) :
    res f h (quot p z) = quot q (f z) := rfl

theorem res_surj {p : MvPolynomial α F} {q : MvPolynomial β F}
    {f : MvPolynomial α F →ₐ[F] MvPolynomial β F} (h : f p = q)
    (hf : Function.Surjective f) : Function.Surjective (res f h) := by
  intro z
  obtain ⟨a,rfl⟩ := surj q z
  obtain ⟨b,rfl⟩ := hf a
  exact ⟨quot p b,rfl⟩

theorem res_kernel {p : MvPolynomial α F} {q : MvPolynomial β F}
    {f : MvPolynomial α F →ₐ[F] MvPolynomial β F} (h : f p = q)
    (hf : Function.Surjective f) {t : MvPolynomial α F}
    (he : ∀ a, f a = 0 ↔ t ∣ a) :
    ∀ a, res f h a = 0 ↔ quot p t ∣ a := by
  intro a
  constructor
  · obtain ⟨b,rfl⟩ := surj p a
    rw [res_quot,eq_zero]
    rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := hf w
    obtain ⟨c,hc⟩ := (he (b-p*v)).mp (by rw [map_sub,map_mul,h,hw,sub_self])
    refine ⟨quot p c,?_⟩
    have eh := congrArg (quot p) hc
    rwa [map_sub,map_mul,map_mul,rel,zero_mul,sub_zero] at eh
  · rintro ⟨b,rfl⟩
    rw [map_mul,res_quot,(he t).mpr dvd_rfl,map_zero,zero_mul]

theorem regular_var {p : MvPolynomial α F} (i : α) (hp : ¬ X i ∣ p) :
    Function.Injective (fun z : RingOf p => quot p (X i) * z) := by
  suffices h : ∀ z, quot p (X i) * z = 0 → z = 0 by
    exact fun a b he => sub_eq_zero.mp (h _ (by rw [mul_sub]; exact sub_eq_zero.mpr he))
  intro z
  obtain ⟨b,rfl⟩ := surj p z
  rw [← map_mul,eq_zero,eq_zero]
  rintro ⟨w,hw⟩
  obtain ⟨c,rfl⟩ := ((MvPolynomial.X_prime (R := F) (i := i)).dvd_or_dvd
    (show X i ∣ p*w from ⟨b,hw.symm⟩)).resolve_left hp
  rw [mul_left_comm p] at hw
  exact ⟨c,mul_left_cancel₀ (X_ne_zero i) hw⟩

def poly : Dilation F (X : α → MvPolynomial α F) where
  toAlgHom := aeval (fun i => Polynomial.C (X i) * Polynomial.X)
  coord _ := aeval_X _ _
  generates := MvPolynomial.adjoin_range_X

theorem homogeneous_layer {p : MvPolynomial α F} {d : ℕ} (hp : p.IsHomogeneous d) :
    p ∈ Dilation.layer F X d := by
  rw [Dilation.layer,← homogeneousSubmodule_one_eq_span_X,homogeneousSubmodule_one_pow]
  exact hp

def dilation {p : MvPolynomial α F} {d : ℕ} (hp : p.IsHomogeneous d) :
    Dilation F (quot p ∘ X) where
  toAlgHom := desc ((Polynomial.mapAlgHom (quot p)).comp poly.toAlgHom)
    (by rw [AlgHom.comp_apply,poly.homogeneous (homogeneous_layer hp)];simp)
  coord i := by
    simp only [Function.comp_apply,desc_quot,AlgHom.comp_apply,poly.coord,map_mul]
    simp
  generates := by
    rw [Set.range_comp, ← AlgHom.map_adjoin,MvPolynomial.adjoin_range_X,Algebra.map_top]
    exact eq_top_iff.mpr (fun a _ => surj p a)

#print axioms dilation
#print axioms res_kernel
#print axioms regular_var
end Kap15.Moving.Cone
end

