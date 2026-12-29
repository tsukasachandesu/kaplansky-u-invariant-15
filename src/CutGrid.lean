import GeneralCut

/-!
# A homogeneous relation for arbitrary finite-difference order

Use a box of exponents of size (k+1)^D.  The extra factor of k copies
of the first coordinate makes the stride positive even at D = 0.
-/

namespace Kap15.Hilbert.CutN
open Module Submodule Filter Kap15.Hilbert.Graded Cut
open scoped Pointwise
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {V J : Submodule F L} {D k : ℕ}

abbrev Grid (D k : ℕ) := Fin D → Fin (k+1)

def monomial {S : Type} [CommRing S] (u : Fin (D+1) → S) (i : Grid D k) :=
  u 0 ^ k * ∏ j : Fin D, part (u 0) (u j.succ) (i j)

theorem pow_lead (D : ℕ) : Lead D (fun n => (n:ℤ)^D) (D.factorial : ℤ) := by
  induction D with
  | zero => exact Eventually.of_forall (fun i => by simp [delta_zero])
  | succ D ih =>
    simpa only [pow_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
      ih.times_arg

theorem eventually_pos {s : Seq} (h : ∀ᶠ i in atTop, 0 < delta D s i) :
    ∀ᶠ i in atTop, 0 < s i := by
  induction D generalizing s with
  | zero => exact h
  | succ D ih => exact diff_pos (ih (s := diff s) h)

theorem small (hg : TailDeg D (growth V)) :
    ∃ k : ℕ, finrank F (V^((D+1)*k) : Submodule F L) < (k+1)^D := by
  let f : Seq := fun i => growth V ((D+1)*i)
  have h : Lead D f 0 := by
    simpa only [mul_zero] using! (tail_iff.mp hg).stride (Nat.succ_pos D)
  have hh := ((pow_lead D).shift_sum 1).sub h
  have he : 0 < (D.factorial : ℤ) - 0 := by rw [sub_zero];exact_mod_cast Nat.factorial_pos D
  obtain ⟨k,hk⟩ := (eventually_pos (hh.mono fun _ e => he.trans_eq e.symm)).exists
  refine ⟨k,?_⟩
  change 0 < ((↑(k+1) : ℤ)^D) - growth V ((D+1)*k) at hk
  have ht := sub_pos.mp hk
  unfold growth dim at ht
  exact_mod_cast ht

theorem mono_cong {a : L} {b : F} {u : Fin (D+1) → L} {v : Fin (D+1) → F}
    (h : ∀ j, Cong V J a b 1 (u j) (v j)) (ha : a ∈ V) (i : Grid D k) :
    Cong V J a b ((D+1)*k) (monomial u i) (monomial v i) := by
  have aux (s : Finset (Fin D)) : Cong V J a b (s.card*k)
      (∏ j ∈ s, part (u 0) (u j.succ) (i j)) (∏ j ∈ s, part (v 0) (v j.succ) (i j)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,Finset.card_empty,zero_mul]
      exact ⟨by simp,by simp⟩
    | @insert j s hj ih =>
      rw [Finset.card_insert_of_notMem hj,Nat.succ_mul,Nat.add_comm,Finset.prod_insert hj,
        Finset.prod_insert hj]
      exact ((h 0).part (h j.succ) ha (i j)).mul ih ha
  have h₀ := ((h 0).pow ha k).mul (aux Finset.univ) ha
  rw [Finset.card_univ,Fintype.card_fin,Nat.add_comm k,←Nat.succ_mul] at h₀
  exact h₀

theorem mono_mem {u : Fin (D+1) → L} (hu : ∀ i, u i ∈ V) (i : Grid D k) :
    monomial u i ∈ V^((D+1)*k) := by
  have hh (j) : Cong V V (u 0) 0 1 (u j) 0 := ⟨by simpa using hu j,by simp⟩
  exact (mono_cong hh (hu 0) i).mem

theorem relation (hv : V.FG) (hg : TailDeg D (growth V)) {u : Fin (D+1) → L}
    (hu : ∀ i, u i ∈ V) :
    ∃ (k : ℕ) (p : Grid D k → F), (∑ i, p i • monomial u i) = 0 ∧ ¬∀ i, p i = 0 := by
  obtain ⟨k,hk⟩ := small hg
  let w : Grid D k → (V^((D+1)*k) : Submodule F L) := fun i => ⟨monomial u i,mono_mem hu i⟩
  have : FiniteDimensional F (V^((D+1)*k) : Submodule F L) := Module.Finite.of_fg (hv.pow _)
  have hn : ¬LinearIndependent F w := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp only [Grid,Fintype.card_fun,Fintype.card_fin] at hh
    exact (not_le_of_gt hk) hh
  rw [Fintype.linearIndependent_iff] at hn
  obtain ⟨p,hp⟩ := not_forall.mp hn
  obtain ⟨he,h₀⟩ := Classical.not_imp.mp hp
  refine ⟨k,p,?_,h₀⟩
  simpa only [map_sum,map_smul,map_zero] using! congrArg (V^((D+1)*k) : Submodule F L).subtype he



theorem coeffs [Infinite F] (p : Grid D k → F)
    (h : ∀ t : Fin D → F, ∑ i, p i * ∏ j : Fin D, t j ^ (i j).val = 0) :
    ∀ i, p i = 0 := by
  induction D with
  | zero =>
    intro i
    have ht := h 0
    simp only [Fintype.prod_empty,mul_one,Fintype.sum_unique] at ht
    exact (congrArg p (Subsingleton.elim i _)).trans ht
  | succ D ih =>
    let e : Fin (k+1) × Grid D k ≃ Grid (D+1) k :=
      Fin.consEquiv (fun _ : Fin (D+1) => Fin (k+1))
    have step (t : Fin D → F) (l : Fin (k+1)) :
        ∑ i : Grid D k, p (e (l,i)) * ∏ j : Fin D, t j ^ (i j).val = 0 := by
      apply Curve.coeff_unique (fun m => ∑ i : Grid D k, p (e (m,i)) *
        ∏ j : Fin D, t j ^ (i j).val) _ l
      intro a
      rw [← h (Fin.cons a t),←e.sum_comp,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
      ring
    intro i
    obtain ⟨⟨l,j⟩,rfl⟩ := e.surjective i
    exact ih (fun i => p (e (l,i))) (fun t => step t l) j

theorem nonzero [Infinite F] {p : Grid D k → F} (hp : ¬∀ i, p i = 0) :
    ∃ u : Fin (D+1) → F, (∑ i, p i * monomial u i) ≠ 0 := by
  by_contra! h
  apply hp
  apply coeffs
  intro t
  simpa [monomial,part] using h (Fin.cons 1 t)

variable {R : Type} [AddCommGroup R] [Module F R]

theorem generic [Infinite F] (f : R →ₗ[F] (Fin (D+1) → F)) (hf : Function.Surjective f)
    {p : Grid D k → F} (hp : ¬∀ i, p i = 0) :
    ∀ᶠ v in general F R, (∑ i, p i * monomial (f v) i) ≠ 0 := by
  apply general_event
  · obtain ⟨u,hu⟩ := nonzero hp
    obtain ⟨v,rfl⟩ := hf u
    exact ⟨v,hu⟩
  intro x hx y
  let w := fun i => Polynomial.C (f x i) + Polynomial.X * Polynomial.C (f y i)
  let q := ∑ i, Polynomial.C (p i) * monomial w i
  have he (t : F) : q.eval t = ∑ i, p i * monomial (f (x + t • y)) i := by
    simp only [q,monomial,part,w,Polynomial.eval_finsetSum,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,map_add,map_smul,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
  have h₀ : q.eval 0 ≠ 0 := by simpa only [he,zero_smul,add_zero] using hx
  filter_upwards [avoid_zero h₀] with t ht
  rw [he] at ht
  exact ht

end Kap15.Hilbert.CutN
