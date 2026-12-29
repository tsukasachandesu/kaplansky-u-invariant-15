import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Separating the weights of defining equations on an affine test scheme

No reducedness or action on the test ring is required. Work in the ideal itself,
viewed as a vector subspace, and eliminate one character at a time.
-/
open Finset
namespace H4.LM.Corrected.Pencil.Diagonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
variable {k M ι : Type} [Field k] [AddCommGroup M] [Module k M]

theorem extract (N : Submodule k M) (c : ι → k) (hc : Function.Injective c)
    (s : Finset ι) (u : ι → M) (h : ∀ n : ℕ, (∑ i ∈ s, c i ^ n • u i) ∈ N) :
    ∀ i ∈ s, u i ∈ N := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | @insert a s ha ih =>
    have diff (n : ℕ) : (∑ i ∈ s, c i ^ n • ((c i - c a) • u i)) ∈ N := by
      have e := N.sub_mem (h (n+1)) (N.smul_mem (c a) (h n))
      rw [smul_sum, ← sum_sub_distrib, sum_insert ha, smul_smul, pow_succ', sub_self, zero_add] at e
      simpa only [sub_smul, smul_sub, smul_smul, pow_succ, mul_comm (c a)] using e
    have rest (i : ι) (hi : i ∈ s) : u i ∈ N := by
      have ne : c i ≠ c a := fun he => ha (hc he ▸ hi)
      exact (N.smul_mem_iff (sub_ne_zero.mpr ne)).mp (ih _ diff i hi)
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have e := h 0
      simp only [pow_zero, one_smul, sum_insert ha] at e
      exact (N.add_mem_iff_left (N.sum_mem rest)).mp e
    · exact rest i hi

variable {A τ : Type} [CommRing A] [Algebra k A]

theorem split_span (c : ι → k) (hc : Function.Injective c) (s : Finset ι) (u : τ → ι → A)
    (J : Ideal A) (inv : ∀ n : ℕ, Ideal.span (Set.range fun t => ∑ i ∈ s, c i ^ n • u t i) = J) :
    Ideal.span (Set.range fun p : τ × ↥s => u p.1 p.2) = J := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨t,i⟩,rfl⟩
    refine extract (J.restrictScalars k) c hc s (u t) ?_ i i.property
    intro n
    rw [Submodule.restrictScalars_mem, ← inv n]
    exact Ideal.subset_span ⟨t,rfl⟩
  · rw [← inv 0]
    apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _
      (Ideal.subset_span ⟨(t,⟨i,hi⟩),rfl⟩)

open MvPolynomial

theorem component_degree (w : ι → ℤ) {e : ℕ} {f : MvPolynomial ι k}
    (hf : f.IsHomogeneous e) (a : ℤ) :
    (weightedHomogeneousComponent w a f).IsHomogeneous e := by
  intro d hd
  rw [← mem_support_iff, support_weightedHomogeneousComponent] at hd
  exact hf (mem_support_iff.mp (mem_filter.mp hd).1)

theorem common_weights [Fintype τ] (w : ι → ℤ) (f : τ → MvPolynomial ι k) :
    ∃ s : Finset ℤ, 0 ∈ s ∧ ∀ t, (∑ a ∈ s, weightedHomogeneousComponent w a (f t)) = f t := by
  classical
  let S (t : τ) := (weightedHomogeneousComponent_finsupp (w := w) (f t)).toFinset
  refine ⟨insert 0 (univ.biUnion S), mem_insert_self .., fun t => ?_⟩
  refine Eq.trans ?_ (sum_weightedHomogeneousComponent w (f t))
  symm
  apply finsum_eq_sum_of_support_subset
  intro a ha
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨t,mem_univ _,Set.Finite.mem_toFinset _ |>.mpr ha⟩)

private theorem weight_product {u : k} (hu : u ≠ 0) (w : ι → ℤ) (d : ι →₀ ℕ) (n : ℕ) :
    ∏ j ∈ d.support, ((u ^ w j) ^ n) ^ d j = (u ^ Finsupp.weight w d) ^ n := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum]
  induction d.support using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, zpow_add₀ hu, mul_pow, ih,
      nsmul_eq_mul, mul_comm (d i : ℤ), zpow_mul, zpow_natCast, pow_right_comm]

/-- On the chart with pivot of weight `b`, the common shift is `e • b`. -/
theorem eval_scaled {w : ι → ℤ} {f : MvPolynomial ι k} {a : ℤ} {e : ℕ}
    (hf : f.IsHomogeneous e) (hw : f.IsWeightedHomogeneous w a)
    {u : k} (hu : u ≠ 0) (x : ι → A) (b : ℤ) (n : ℕ) :
    eval₂ (algebraMap k A) (fun j => (u ^ (w j - b)) ^ n • x j) f =
      (u ^ (a - e • b)) ^ n • eval₂ (algebraMap k A) x f := by
  rw [eval₂_eq, eval₂_eq, smul_sum]
  apply sum_congr rfl
  intro d hd
  simp only [smul_pow, prod_smul, Algebra.mul_smul_comm]
  have he : Finsupp.weight (fun j => w j - b) d = a - e • b := by
    rw [← hw (mem_support_iff.mp hd), hf.degree_eq_sum_deg_support hd]
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_sub, sum_sub_distrib, sum_nsmul_assoc]
  rw [weight_product hu (fun j => w j - b) d n, he]

/-- One finite family works simultaneously over every test algebra and every pivot.
    Invariance under iterates of a single scaling suffices, including for nonreduced centres. -/
theorem equations [Fintype τ] {e : ℕ} (f : τ → MvPolynomial ι k)
    (hf : ∀ t, (f t).IsHomogeneous e) (w : ι → ℤ) {u : k} (hu : u ≠ 0)
    (inj : Function.Injective fun a : ℤ => u ^ a) :
    ∃ (s : Finset ℤ) (_ : 0 ∈ s) (g : τ × ↥s → MvPolynomial ι k),
      (∀ p, (g p).IsHomogeneous e) ∧ (∀ p, (g p).IsWeightedHomogeneous w p.2.val) ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x : ι → R) (b : ℤ) (J : Ideal R),
        (∀ n : ℕ, Ideal.span (Set.range fun t => eval₂ (algebraMap k R)
          (fun i => (u ^ (w i - b)) ^ n • x i) (f t)) = J) →
        Ideal.span (Set.range fun p => eval₂ (algebraMap k R) x (g p)) = J := by
  obtain ⟨s,hs,he⟩ := common_weights w f
  let G (t : τ) (a : ℤ) := weightedHomogeneousComponent w a (f t)
  have hd (t : τ) (a : ℤ) : (G t a).IsHomogeneous e := component_degree w (hf t) a
  have hw (t : τ) (a : ℤ) : (G t a).IsWeightedHomogeneous w a :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  refine ⟨s,hs,fun p => G p.1 p.2,fun _ => hd _ _,fun _ => hw _ _,?_⟩
  intro R _ _ x b J h
  apply split_span (fun a : ℤ => u ^ (a - e • b)) (fun _ _ eq => sub_left_inj.mp (inj eq))
    s (fun t a => eval₂ (algebraMap k R) x (G t a)) J
  intro n
  refine Eq.trans ?_ (h n)
  congr 2
  funext t
  conv_rhs => rw [← he t, eval₂_sum]
  apply sum_congr rfl
  intro a _
  exact (eval_scaled (hd t a) (hw t a) hu x b n).symm

#print axioms component_degree
#print axioms common_weights
#print axioms eval_scaled
#print axioms equations
#print axioms extract
#print axioms split_span
end H4.LM.Corrected.Pencil.Diagonal
