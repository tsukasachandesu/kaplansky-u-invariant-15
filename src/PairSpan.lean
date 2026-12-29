import PairBasic

/-!
# Matching values are the only conditions in high degree

If the columns include D times the standard basis and D does not vanish
at the node, we can remove any unmatched coefficient at the node using
those columns. The extra summand is precisely a copy of the fibre.
-/

noncomputable section
namespace Kap15.Section
open Submodule Hilbert Hilbert.Graded Polynomial
open scoped Pointwise
set_option maxHeartbeats 650000
variable {E ι κ : Type} [Field E] [DecidableEq ι]

def enlarged (a b : κ → (ι → E[X])) (l D : E[X]) (n : ℕ) :=
  together a b l n ⊔ LinearMap.range (isolated D)

omit [DecidableEq ι] in
theorem reduce_at [NeZero (2 : E)] {a b : κ → ι → E[X]} {l D : E[X]} {t : E} {n : ℕ} (hl : l.natDegree = 1)
    (ht : ∀ r : E[X], r.eval t = 0 → l ∣ r)
    {j : κ} (hj : (a j,(0:(ι → E[X]))) ∈ enlarged a b l D n) {p : E[X]} (hp : p.natDegree ≤ n+1) :
    (p • a j,(0:(ι → E[X]))) ∈ enlarged a b l D n := by
  have hv : (p-C (p.eval t)).natDegree ≤ n+1 :=
    (natDegree_sub_le _ _).trans (max_le hp (by simp))
  have he := vanishing a b hl j hv (ht _ (by simp))
  have hh := add_mem (show ((p-C (p.eval t)) • a j,(0:(ι → E[X]))) ∈ enlarged a b l D n from
    Submodule.mem_sup_left he) ((enlarged a b l D n).smul_mem (p.eval t) hj)
  have hc : C (p.eval t) • a j = (p.eval t) • a j :=
    by funext i; simp [smul_eq_C_mul]
  rw [sub_smul,hc] at hh
  simpa only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,sub_add_cancel,add_zero] using hh

theorem basis_mem {a : κ → ι → E[X]} {D : E[X]} {σ : ι → κ} (b : κ → (ι → E[X])) (l : E[X]) (n : ℕ)
    (ha : ∀ i, a (σ i) = Pi.single i D) (i : ι) :
    (a (σ i),(0:(ι → E[X]))) ∈ enlarged a b l D n := by
  apply Submodule.mem_sup_right
  refine ⟨Pi.single i (1:E),?_⟩
  rw [ha]
  ext k <;> by_cases h : k = i <;> simp [isolated,Pi.single_apply,h]

variable [Fintype ι]

theorem isolated_prod {a : κ → ι → E[X]} {D : E[X]} {σ : ι → κ} (b : κ → (ι → E[X])) (n : ℕ) (ha : ∀ i, a (σ i) = Pi.single i D) :
    LinearMap.range (isolated D) ≤ (lineSpace E a n).prod (lineSpace E b n) := by
  rintro _ ⟨c,rfl⟩
  refine ⟨?_,zero_mem _⟩
  have he : (isolated D c).1 = ∑ i, c i • a (σ i) := by
    funext k
    simp [isolated,Finset.sum_apply,ha,Pi.single_apply,smul_eq_C_mul]
  rw [he]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (generator_mem E _ _ _)

theorem all_constants {a : κ → ι → E[X]} {D : E[X]} {σ : ι → κ} [NeZero (2 : E)] {l : E[X]} {t : E} {n : ℕ} (hl : l.natDegree = 1)
    (ht : ∀ r : E[X], r.eval t = 0 → l ∣ r) (hD : D.eval t ≠ 0)
    (ha : ∀ i, a (σ i) = Pi.single i D) (hn : D.natDegree ≤ n+1)
    (hx : ∀ j i, (a j i).natDegree ≤ n+1) (b : κ → (ι → E[X])) (j : κ) :
    (a j,(0:(ι → E[X]))) ∈ enlarged a b l D n := by
  let U := enlarged a b l D n
  have hs : (D • a j,(0:(ι → E[X]))) ∈ U := by
    have he : (D • a j,(0:(ι → E[X]))) = ∑ i, (a j i • a (σ i),(0:(ι → E[X]))) := by
      apply Prod.ext
      · funext k
        simp [Prod.fst_sum,Finset.sum_apply,ha,Pi.single_apply,mul_comm]
      · simp [Prod.snd_sum]
    rw [he]
    exact sum_mem fun i _ => reduce_at hl ht (basis_mem b l n ha i) (hx _ _)
  have hv : (D-C (D.eval t)).natDegree ≤ n+1 :=
    (natDegree_sub_le _ _).trans (max_le hn (by simp))
  have he : ((D-C (D.eval t)) • a j,(0:(ι → E[X]))) ∈ U :=
    Submodule.mem_sup_left (vanishing a b hl j hv (ht _ (by simp)))
  have hm := sub_mem hs he
  have hc : C (D.eval t) • a j = (D.eval t) • a j :=
    by funext i; simp [smul_eq_C_mul]
  rw [sub_smul,hc] at hm
  have hm' : (D.eval t) • (a j,(0:(ι → E[X]))) ∈ U := by
    simpa only [Prod.smul_mk,smul_zero,Prod.mk_sub_mk,sub_sub_cancel,sub_zero] using hm
  simpa only [inv_smul_smul₀ hD] using U.smul_mem (D.eval t)⁻¹ hm'

theorem enlarged_eq {a : κ → ι → E[X]} {D : E[X]} {σ : ι → κ} [NeZero (2 : E)] {l : E[X]} {t : E} {n : ℕ} (hl : l.natDegree = 1)
    (ht : ∀ r : E[X], r.eval t = 0 → l ∣ r) (hD : D.eval t ≠ 0)
    (ha : ∀ i, a (σ i) = Pi.single i D) (hn : D.natDegree ≤ n+1)
    (hx : ∀ j i, (a j i).natDegree ≤ n+1) (b : κ → (ι → E[X])) :
    enlarged a b l D n = (lineSpace E a (n+1)).prod (lineSpace E b (n+1)) := by
  let U := enlarged a b l D n
  apply le_antisymm (sup_le (together_prod hl _ _ _) (isolated_prod _ _ ha))
  have h1 : lineSpace E a (n+1) ≤ U.comap (LinearMap.inl E (ι → E[X]) (ι → E[X])) := by
    apply lineSpace_le.mpr
    exact fun j _ hp => reduce_at hl ht (all_constants hl ht hD ha hn hx b j) hp
  have h2 : lineSpace E b (n+1) ≤ U.comap (LinearMap.inr E (ι → E[X]) (ι → E[X])) := by
    apply lineSpace_le.mpr
    intro j p hp
    have he : (p • a j,p • b j) ∈ U := Submodule.mem_sup_left (diagonal_mem a b l j hp)
    have he' : (p • a j,(0:(ι → E[X]))) ∈ U := h1 (section_mem a j hp)
    change ((0:(ι → E[X])),p • b j) ∈ U
    simpa using sub_mem he he'
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have mx : (x,(0:(ι → E[X]))) ∈ U := h1 hx
  have my : ((0:(ι → E[X])),y) ∈ U := h2 hy
  change (x,y) ∈ U
  simpa using add_mem mx my

end Kap15.Section
#print axioms Kap15.Section.enlarged_eq
