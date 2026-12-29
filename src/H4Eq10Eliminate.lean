import H4Eq10Generic

/-! # 左核を変数にした多項式イデアルをパラメータ環へ縮約する -/
noncomputable section
open TrivSqZeroExt MvPolynomial H4.LM.Bertini
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k K R σ ι : Type} [Field k] [Field K] [CommRing R]

theorem eliminate {B : Type} [CommRing B] (α : PA σ k →+* B) (I : Ideal B)
    (h : ∀ {J : Type} [Field J] (v : B →+* J), I ≤ RingHom.ker v →
      Function.Injective (v.comp α) → False) :
    ∃ P : PA σ k, P ≠ 0 ∧ α P ∈ I := by
  classical
  let S := (nonZeroDivisors (PA σ k)).map α
  by_contra! nh
  have hS : Disjoint (I : Set B) (S : Set B) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨P,hP,rfl⟩
    exact nh P (nonZeroDivisors.ne_zero hP) hx
  obtain ⟨p,hp,hle,dis⟩ := Ideal.exists_le_prime_disjoint _ _ hS
  let A := B ⧸ p
  let J := FractionRing A
  let v := (algebraMap A J).comp (Ideal.Quotient.mk p)
  have hv (x : B) : v x = 0 ↔ x ∈ p := by
    rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective A J),
      Ideal.Quotient.eq_zero_iff_mem]
  apply h v (fun y hy => (hv _).mpr (hle hy))
  rw [RingHom.injective_iff_ker_eq_bot,RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  by_contra hne
  exact Set.disjoint_left.mp dis ((hv (α x)).mp hx)
    ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr hne,rfl⟩

variable [Algebra k R] [Fintype ι] (F : ι → PA σ R)

def bad (k : Type) [Field k] [Algebra k R] (r : ι) : Ideal (PA ι (PA σ R)) :=
  Ideal.span (insert (X r - 1) (Set.range (fun l => C (F l)) ∪
    Set.range (fun d : Derivation k R R => ∑ l, X l * C (vertical d (F l)))))

theorem bad_iff (r : ι) (v : PA ι (PA σ R) →+* K) :
    bad F k r ≤ RingHom.ker v ↔
      v (X r) = 1 ∧ (∀ l, v (C (F l)) = 0) ∧
      ∀ d : Derivation k R R, ∑ l, v (X l) * v (C (vertical d (F l))) = 0 := by
  simp [bad,Ideal.span_le,Set.insert_subset_iff,Set.union_subset_iff,Set.range_subset_iff,
    RingHom.mem_ker,sub_eq_zero]

theorem avoid_row [Algebra.Smooth k R] [CharZero k] (h : Moving F) (r : ι) :
    ∃ P : PA σ k, P ≠ 0 ∧ C (MvPolynomial.map (algebraMap k R) P) ∈ bad F k r := by
  let α : PA σ k →+* PA ι (PA σ R) := C.comp (MvPolynomial.map (algebraMap k R))
  apply eliminate α
  intro J _ v hv inj
  let u := (v.comp C).comp C
  let b : σ → J := fun j => v (C (X j))
  have e : eval₂Hom u b = v.comp C := by
    apply MvPolynomial.ringHom_ext <;> intro l <;> simp [u,b]
  have he : eval₂Hom (u.comp (algebraMap k R)) b = v.comp α := by
    apply MvPolynomial.ringHom_ext <;> intro l <;> simp [α,u,b]
  obtain ⟨hr,hz,hd⟩ := (bad_iff F r v).mp hv
  have z := generic F h u b (by rwa [he]) (by rw [e]; exact hz)
      (fun l => v (X l)) (fun d => by rw [e]; exact hd d) r
  exact one_ne_zero (hr.symm.trans z)

#print axioms avoid_row
end H4.Stacks433.Eq10.Transverse
end
