import H4GlobalIntersection
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! 実際の余次元の計算。下界は変数を順に零にする素イデアル列、
上界は Krull の高さ定理による。 -/
noncomputable section
open MvPolynomial AlgebraicGeometry
namespace H4.Orthogonal.BigCell
open Transverse
set_option maxHeartbeats 350000

private theorem upper_bound {R ι : Type} [CommRing R] [IsNoetherianRing R] [Fintype ι]
    (x : ι → R) (P : Ideal R) [P.IsPrime] (e : P = Ideal.span (Set.range x)) :
    P.height ≤ Fintype.card ι := by
  classical
  let t := Finset.univ.image x
  have he : Ideal.span (t : Set R) = P := by simp [t,e]
  have hx : P ∈ (Ideal.span (t : Set R)).minimalPrimes := by
    rw [he]
    exact ⟨⟨inferInstance,le_rfl⟩,fun _ h _ => h.2⟩
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hx).trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans (le_of_eq (Finset.card_univ))))

private theorem lower_bound {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    (σ : Type) [Fintype σ] (g : A →+* B) :
    (Ideal.map C (RingHom.ker g) : Ideal (MvPolynomial σ A)).height + Fintype.card σ ≤
      (RingHom.ker (g.comp (constantCoeff : MvPolynomial σ A →+* A))).height := by
  classical
  let f (s : Finset σ) : MvPolynomial σ A →+* MvPolynomial σ B :=
    eval₂Hom (C.comp g) fun j => if j ∈ s then 0 else X j
  have base : f ∅ = MvPolynomial.map g := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [f]
  have step (s : Finset σ) (i : σ) (hi : i ∉ s) :
      RingHom.ker (f s) < RingHom.ker (f (insert i s)) := by
    let h : MvPolynomial σ B →+* MvPolynomial σ B :=
      eval₂Hom C (fun j => if j = i then 0 else X j)
    have comp : f (insert i s) = h.comp (f s) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [f,h]
      · intro j
        by_cases e : j = i
        · subst j; simp [h,f,hi]
        · by_cases hj : j ∈ s <;> simp [h,f,hj,e]
    apply lt_of_le_not_ge
    · rw [comp]
      intro x hx
      rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]
    · intro le
      have hx : X i ∈ RingHom.ker (f (insert i s)) := by simp [RingHom.mem_ker,f]
      have := le hx
      simp [RingHom.mem_ker,f,hi,X_ne_zero] at this
  have prime (s : Finset σ) : (RingHom.ker (f s)).IsPrime := RingHom.ker_isPrime _
  have chain (s : Finset σ) :
      (RingHom.ker (f ∅)).height + s.card ≤ (RingHom.ker (f s)).height := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact (add_le_add_left ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime (step s i hi))
  have e : f Finset.univ = C.comp (g.comp constantCoeff) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [f]
  have bound := chain Finset.univ
  rw [base,ker_map,Finset.card_univ,e] at bound
  exact bound.trans (Ideal.height_mono fun x hx =>
    RingHom.mem_ker.mpr (C_injective σ B (by rw [map_zero]; exact hx)))

theorem vars_height (σ A : Type) [Fintype σ] [CommRing A] [IsDomain A] [IsNoetherianRing A] :
    (idealOfVars σ A).height = Fintype.card σ := by
  have : (idealOfVars σ A).IsPrime := prime_variables _ _
  refine le_antisymm (upper_bound X _ rfl) ?_
  rw [vars_ker]
  exact le_trans (le_add_self) (lower_bound σ (RingHom.id A))

variable (m : ℕ) (k : Type) [Field k]
theorem incidence_height : (pointIdeal m k).height = Fintype.card (Normal m) := by
  have : (pointIdeal m k).IsPrime := pointIdeal_prime _ _
  apply le_antisymm
  · apply upper_bound (R := Ring m k) (fun i : Normal m => C (X i))
    rw [pointIdeal,first,idealOfVars,Ideal.map_span,← Set.range_comp]
    rfl
  · let A := MvPolynomial (Normal m) k
    let P := pointIdeal m k
    have h : idealOfVars (Normal m) k ≤ P.under A :=
      Ideal.map_le_iff_le_comap.mp (show pointIdeal m k ≤ P from le_rfl)
    have e := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under A) P
    rw [← vars_height (Normal m) k]
    exact (Ideal.height_mono h).trans (e.ge.trans' le_self_add)

theorem origin_height :
    (RingHom.ker (origin (Normal m) (Along m) k)).height =
      (Fintype.card (Normal m) : ℕ∞) + Fintype.card (Along m) := by
  apply le_antisymm
  · have : (RingHom.ker (origin (Normal m) (Along m) k)).IsPrime := RingHom.ker_isPrime _
    rw [← Nat.cast_add,← Fintype.card_sum]
    apply upper_bound (R := Ring m k) (Sum.elim (fun i : Normal m => C (X i)) (X (σ := Along m)))
    rw [Set.Sum.elim_range,Ideal.span_union,← sum_eq,first,second,idealOfVars,Ideal.map_span,
      ← Set.range_comp]
    rfl
  · rw [← incidence_height m k,pointIdeal,first,vars_ker,origin]
    exact lower_bound (A := MvPolynomial (Normal m) k) (B := k) (Along m) constantCoeff

theorem codimensions :
    Order.coheight (incidencePt m k) = Fintype.card (Normal m) ∧
    Order.coheight (schubertPt m k) = Fintype.card (Along m) ∧
    Order.coheight (originPt m k) =
      Order.coheight (incidencePt m k) + Order.coheight (schubertPt m k) := by
  have h₁ := (idealHeight_eq_coheight (.of (Ring m k)) (incidencePt m k)).symm.trans
    (incidence_height m k)
  have h₂ := (idealHeight_eq_coheight (.of (Ring m k)) (schubertPt m k)).symm.trans
    (vars_height (Along m) (MvPolynomial (Normal m) k))
  refine ⟨h₁,h₂,?_⟩
  rw [h₁,h₂]
  exact (idealHeight_eq_coheight (.of (Ring m k)) (originPt m k)).symm.trans (origin_height m k)

open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Product.Moving
open Topology

/-- 大域的な交叉は余次元の和を満たす。 -/
theorem Realization.proper {n : ℕ} {V : Scheme.{0}} {j : affine m k ⟶ V} [IsOpenImmersion j]
    (d : Realization j n) : Proper (j (incidencePt m k)) (j (schubertPt m k)) := by
  intro t ht kt
  have h : t ∈ closure ({j (incidencePt m k)} : Set V) ∩ closure {j (schubertPt m k)} :=
    ⟨specializes_iff_mem_closure.mp ht,specializes_iff_mem_closure.mp kt⟩
  rw [d.global_support,Set.mem_singleton_iff] at h
  rw [h,coheight_eq_of_isOpenImmersion,coheight_eq_of_isOpenImmersion,coheight_eq_of_isOpenImmersion]
  exact (codimensions m k).2.2.ge

theorem degree_of_incidence {V : Scheme.{0}} (j : affine m k ⟶ V) [IsOpenImmersion j] (c : ℤ) :
    prime c (j (incidencePt m k)) ∈ H4.Generic.Cycles.degree V c (Fintype.card (Normal m)) := by
  classical
  refine ⟨Finsupp.single (j (incidencePt m k)) 1, ?_,rfl⟩
  intro x hx
  have he := gen_mem (j (incidencePt m k)) (Finsupp.mem_support_iff.mpr hx)
  rw [he,coheight_eq_of_isOpenImmersion]
  exact (codimensions m k).1

theorem degree_eight {V : Scheme.{0}} (j : affine 5 k ⟶ V) [IsOpenImmersion j] (c : ℤ) :
    prime c (j (incidencePt 5 k)) ∈ H4.Generic.Cycles.degree V c 8 := by
  rw [← dimensions15.1]
  exact degree_of_incidence 5 k j c

theorem degree_five {V : Scheme.{0}} (j : affine 2 k ⟶ V) [IsOpenImmersion j] (c : ℤ) :
    prime c (j (incidencePt 2 k)) ∈ H4.Generic.Cycles.degree V c 5 := by
  rw [← dimensions9.1]
  exact degree_of_incidence 2 k j c

end H4.Orthogonal.BigCell
#print axioms H4.Orthogonal.BigCell.codimensions
#print axioms H4.Orthogonal.BigCell.Realization.proper
#print axioms H4.Orthogonal.BigCell.degree_eight
#print axioms H4.Orthogonal.BigCell.degree_five
end
