import H4GeometricQuadric

/-! The first and second coordinate sections on the standard open.
Setting the first variable equal to zero replaces the form by its tail. -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts
open QuadricCycle.Chart MvPolynomial
variable {F : Type} [Field F] {m : ℕ}
set_option maxHeartbeats 600000

abbrev R (a : Fin (m+3) → F) := RingOf a lastForm
abbrev x (a : Fin (m+3) → F) := coordinate a lastForm

section Slice
variable (a : Fin (m+3) → F)

private theorem relation :
    ∑ i, algebraMap F (R a) (a i) * x a i ^ 2 = 0 := by
  have h : Ideal.Quotient.mk (defining a lastForm) (eqn a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [eqn,map_sum] at h
  simp only [map_mul,map_pow] at h
  exact h

private theorem unit_coord : x a (Fin.last (m+2)) = 1 := by
  have h : Ideal.Quotient.mk (defining a lastForm) (slice lastForm - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [lastSlice,map_sub,map_one] at h
  exact sub_eq_zero.mp h

private def evaluate {S : Type} [CommRing S] [Algebra F S] (y : Fin (m+3) → S)
    (hq : ∑ i, algebraMap F S (a i) * y i ^ 2 = 0) (hu : y (Fin.last (m+2)) = 1) :
    R a →ₐ[F] S := by
  apply Ideal.Quotient.liftₐ _ (aeval y)
  change defining a lastForm ≤ RingHom.ker (aeval (R := F) y)
  rw [defining,Ideal.span_le]
  rintro p hp
  change aeval y p = 0
  rcases Set.mem_insert_iff.mp hp with rfl | h
  · simpa only [eqn,map_sum,map_mul,map_pow,aeval_C,aeval_X] using hq
  · rw [Set.mem_singleton_iff.mp h,lastSlice,map_sub,map_one,aeval_X,hu,sub_self]

theorem first_ne [CharZero F] (ha : ∀ i, a i ≠ 0) : x a 0 ≠ 0 := by
  have := chart_field a ha
  have h : (equationsEquiv a ha (x a 0)).val = Hilbert.standard a 0 :=
    MvPolynomial.aeval_X (R := F) (Hilbert.standard a) 0
  intro he
  rw [he,map_zero] at h
  change (0 : Chart a) = Hilbert.standard a (0 : Fin (m+1)).castSucc.castSucc at h
  rw [Hilbert.standard_front] at h
  have hi : Function.Injective (Hilbert.inclusion a) :=
    (algebraMap (ChartFrac F m) (Chart a)).injective.comp
      (IsFractionRing.injective (ChartPoly F m) (ChartFrac F m))
  exact X_ne_zero _ (hi (h.symm.trans (map_zero _).symm))

end Slice

variable (a : Fin (m+4) → F)
abbrev tail (a : Fin (m+4) → F) := a ∘ Fin.succ

def cut : R a →ₐ[F] R (tail a) :=
  evaluate a (Fin.cons (α := fun _ => R (tail a)) 0 (x (tail a))) (by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,pow_two,mul_zero,zero_add]
    simp only [← pow_two]
    exact relation (tail a))
    (by
      change Fin.cons (α := fun _ => R (tail a)) 0 (x (tail a)) (Fin.last (m+2)).succ = 1
      rw [Fin.cons_succ,unit_coord])

theorem cut_zero : cut a (x a 0) = 0 := by
  exact (aeval_X (R := F) (Fin.cons (α := fun _ => R (tail a)) 0 (x (tail a))) 0).trans
    (Fin.cons_zero ..)

theorem cut_succ (i : Fin (m+3)) : cut a (x a i.succ) = x (tail a) i := by
  exact (aeval_X (R := F) (Fin.cons (α := fun _ => R (tail a)) 0 (x (tail a))) i.succ).trans
    (Fin.cons_succ ..)

theorem cut_surjective : Function.Surjective (cut a) := by
  rintro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective F _ y
  let v := aeval (R := F) (x a ∘ Fin.succ)
  have he : (cut a).comp v = Ideal.Quotient.mkₐ F (defining (tail a) lastForm) := by
    ext i : 1
    rw [AlgHom.comp_apply,show v (X i) = x a i.succ from aeval_X _ _,cut_succ]
    rfl
  exact ⟨v p,DFunLike.congr_fun he p⟩

private theorem drop_zero {S : Type} [CommRing S] [Algebra F S]
    (f : R a →ₐ[F] S) (h0 : f (x a 0) = 0) :
    ∑ i, algebraMap F S (tail a i) * (f (x a i.succ)) ^ 2 = 0 := by
  have h := congrArg f (relation a)
  rw [map_sum,Fin.sum_univ_succ] at h
  simp only [map_mul,AlgHom.commutes,h0,map_zero,pow_two,mul_zero,zero_add] at h ⊢
  exact h

private theorem factor_cut {S : Type} [CommRing S] [Algebra F S]
    (f : R a →ₐ[F] S) (h0 : f (x a 0) = 0) :
    ∃ s : R (tail a) →ₐ[F] S, s.comp (cut a) = f := by
  let s := evaluate (tail a) (f ∘ x a ∘ Fin.succ) (drop_zero a f h0) (by
    change f (x a (Fin.last (m+3))) = 1
    rw [unit_coord,map_one])
  refine ⟨s,?_⟩
  apply Ideal.Quotient.algHom_ext
  ext i : 1
  change s (cut a (x a i)) = f (x a i)
  cases i using Fin.cases with
  | zero => rw [cut_zero,map_zero,h0]
  | succ j => rw [cut_succ]; exact aeval_X (R := F) (f ∘ x a ∘ Fin.succ) j

private theorem kernel_of_factor {A B : Type} [CommRing A] [CommRing B] [Algebra F A]
    [Algebra F B] (q : A →ₐ[F] B) (t : A) (ht : q t = 0)
    (hf : ∀ {S : Type} [CommRing S] [Algebra F S] (f : A →ₐ[F] S), f t = 0 →
      ∃ s : B →ₐ[F] S, s.comp q = f) : RingHom.ker q = Ideal.span {t} := by
  let π := Ideal.Quotient.mkₐ F (Ideal.span {t})
  have h0 : π t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨s,e⟩ := hf π h0
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))
  intro y hy
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π y = 0
  rw [←e,AlgHom.comp_apply,show q y = 0 from hy,map_zero]

theorem cut_kernel : RingHom.ker (cut a) = Ideal.span {x a 0} :=
  kernel_of_factor (cut a) (x a 0) (cut_zero a) (fun f h => factor_cut a f h)

#print axioms cut_kernel

section Heights
variable [CharZero F]

theorem domain {b : Fin (m+3) → F} (hb : ∀ i, b i ≠ 0) : IsDomain (R b) := by
  have := chart_field b hb
  exact affineDomain b hb

theorem cut_height (ha : ∀ i, a i ≠ 0) : (RingHom.ker (cut a)).height = 1 := by
  have := domain ha
  have := domain (b := tail a) (fun i => ha i.succ)
  rw [cut_kernel]
  refine Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (first_ne a ha)) fun h => ?_
  have := h.map (cut a)
  rw [cut_zero] at this
  exact not_isUnit_zero this

variable (b : Fin (m+5) → F)

abbrev twice := (cut (tail b)).comp (cut b)

omit [CharZero F] in
theorem twice_kernel : RingHom.ker (twice b) =
    Ideal.span {x b 0, x b (Fin.succ 0)} := by
  have e := Ideal.comap_map_of_surjective' (cut b) (cut_surjective b)
    (Ideal.span {x b (Fin.succ 0)})
  rw [Ideal.map_span,Set.image_singleton,cut_succ,← cut_kernel,AlgHom.comap_ker,cut_kernel] at e
  rw [twice,e,sup_comm,Ideal.span_insert]

theorem twice_height (hb : ∀ i, b i ≠ 0) : (RingHom.ker (twice b)).height = 2 := by
  have h₁ : ∀ i, tail b i ≠ 0 := fun i => hb i.succ
  have := domain h₁
  have := domain (b := tail (tail b)) (fun i => h₁ i.succ)
  have := RingHom.ker_isPrime (cut b)
  have hp := RingHom.ker_isPrime (twice b)
  apply le_antisymm
  · have H : RingHom.ker (twice b) ∈ (Ideal.span {x b 0, x b (Fin.succ 0)}).minimalPrimes := by
      rw [← twice_kernel]
      exact ⟨⟨hp,le_rfl⟩,fun _ h _ => h.2⟩
    apply (Ideal.height_le_card_of_mem_minimalPrimes_span (by simp) H).trans
    have h := Set.ncard_insert_le (x b 0) {x b (Fin.succ 0)}
    rw [Set.ncard_singleton] at h
    exact_mod_cast h
  · have lt : RingHom.ker (cut b) < RingHom.ker (twice b) := by
      refine lt_of_le_not_ge (fun y hy => ?_) fun le => first_ne (tail b) h₁ ?_
      · change cut (tail b) (cut b y) = 0
        rw [show cut b y = 0 from hy,map_zero]
      · rw [← cut_succ b]
        apply le
        change cut (tail b) (cut b (x b (Fin.succ 0))) = 0
        rw [cut_succ,cut_zero]
    have h := Ideal.height_add_one_le_of_lt_of_isPrime lt
    rw [cut_height b hb,one_add_one_eq_two] at h
    exact h

end Heights
#print axioms cut_height
#print axioms twice_height
end Kap15.H4Coordinates.Cuts
end
