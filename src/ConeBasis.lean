import ConePair

/-! Independence from the chosen basis of a linear space. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial Submodule Filter Kap15.Hilbert
variable {F σ α β τ ι κ : Type} [Field F] [Fintype σ] [DecidableEq σ] {a : σ → F}
    [Fintype α] [Fintype β]

theorem realize {w : α → σ → F} {A : Type} [CommRing A] [Algebra F A] (z : α → A)
    (hz : diagonal a A (vec w z) = 0) :
    ∃ f : RingOf (equation w a) →ₐ[F] A, f ∘ point w a = vec w z := by
  have he : (aeval z) (equation w a) = 0 := by
    rw [equation,diagonal_map,vec_map,show (aeval z : MvPolynomial α F →ₐ[F] A) ∘ X = z
      from funext fun i => aeval_X _ i,hz]
  refine ⟨desc (aeval z) he,?_⟩
  rw [point,vec_map]
  have h : desc (aeval z) he ∘ (quot (equation w a) ∘ X) = z :=
    funext fun i => aeval_X _ i
  rw [h]

theorem express {w : α → σ → F} {v : β → σ → F}
    (hle : span F (Set.range v) ≤ span F (Set.range w))
    {A : Type} [CommRing A] [Algebra F A] (x : β → A) :
    ∃ z : α → A, vec w z = vec v x := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun F).mp
    (show v i ∈ span F (Set.range w) from hle (subset_span (Set.mem_range_self i)))
  refine ⟨fun j => ∑ k, c k j • x k,?_⟩
  ext i
  rw [vec,vec]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hv := congrFun (hc k) i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hv
  simp only [← Finset.sum_smul,mul_comm (w _ i),hv]

theorem realizes_surj {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B) {x : σ → A} {y : σ → B} (h : f ∘ x = y) (D : Dilation F y) :
    Function.Surjective f := by
  have hs : Algebra.adjoin F (Set.range y) ≤ f.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨x i,congrFun h i⟩
  rw [D.generates] at hs
  exact fun b => hs (show b ∈ (⊤ : Subalgebra F B) from trivial)

variable [Fintype τ] [DecidableEq τ]
    (E : Type) [Field E] [Algebra F E] [Algebra (Params τ σ F) E]
    [IsScalarTower F (Params τ σ F) E] (s : Sweep a τ)
    [Fintype ι] [Fintype κ] {g : κ → ι → MvPolynomial σ F} {d : κ → ℕ} {m n : ℕ}

theorem sequence_le {w : Fin m → σ → F} {v : Fin n → σ → F}
    (hw : LinearIndependent F w) (hv : LinearIndependent F v)
    (hle : span F (Set.range v) ≤ span F (Set.range w))
    (hg : ∀ j i, (g j i).IsHomogeneous (d j)) (r : ℕ) :
    sequence E s v g r ≤ sequence E s w g r := by
  obtain ⟨z,hz⟩ := express hle (quot (equation v a) ∘ X)
  change vec w z = point v a at hz
  obtain ⟨f,hf⟩ := realize (a := a) z (hz.symm ▸ point_null v a)
  rw [hz] at hf
  have D := pointDilation v a hv
  have hsur := extendMap_surj E (realizes_surj f hf D)
  have hspan := extendMap_span E (coord_mem (point w a) f)
  rw [hf] at hspan
  have hm := map_rows ((pointDilation w a hw).extend E) (D.extend E) (extendMap E f)
    hsur hspan (s.entries E (point w a) hg) r
  rw [s.restrict E _ _ f,hf] at hm
  unfold sequence Sweep.sectionDim Graded.dim
  rw [← hm]
  exact Int.ofNat_le.mpr (Submodule.finrank_map_le _ _)

theorem sequence_eq {w : Fin m → σ → F} {v : Fin n → σ → F}
    (hw : LinearIndependent F w) (hv : LinearIndependent F v)
    (he : span F (Set.range v) = span F (Set.range w))
    (hg : ∀ j i, (g j i).IsHomogeneous (d j)) : sequence E s v g = sequence E s w g :=
  funext fun r => le_antisymm (sequence_le E s hw hv he.le hg r)
    (sequence_le E s hv hw he.ge hg r)

theorem full_span {w : Fin m → σ → F} (hw : LinearIndependent F w)
    (hc : Fintype.card σ = m) : span F (Set.range w) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hw,Fintype.card_fin,Module.finrank_pi,hc]

#print axioms sequence_eq
end Kap15.Moving.Cone
end

