import H4SplitPoint

/-!
# Odd orthogonal Schubert conditions in codimension eight on OGr(6,15)

Buch–Kresch–Tamvakis, A Giambelli formula for isotropic Grassmannians,
§2.1, (11), with n = 7, k = 1. We use the flag-rank formulation as in
PaperLib/AlgebraicGeometry/FlagVarieties/SchubertVariety.lean. Only
opposition at steps 1 and 9 enters the intersection calculation.
-/
noncomputable section
open Module AlgebraicGeometry CategoryTheory Topology
namespace H4.Orthogonal.BigCell.Schubert
set_option maxHeartbeats 550000

structure Shape where
  part : Fin 6 → ℕ
  decreasing : Antitone part
  strict : ∀ i j, i < j → 1 < part j → part j < part i
  weight : ∑ i, part i = 8

/-- Zero-based input. The resulting flag dimension is one-based. -/
def pivot (p : Shape) (j : Fin 6) : ℕ :=
  10 + j.val - (p.part j +
    (Finset.univ.filter (fun i => i ≤ j ∧ p.part i + p.part j > 2 + j.val - i.val)).card)

def SingleRow (p : Shape) : Prop := p.part 1 = 0

theorem small_second (p : Shape) (h : ¬ SingleRow p) : pivot p 1 ≤ 9 := by
  have h1 : 1 ≤ p.part 1 := Nat.one_le_iff_ne_zero.mpr h
  have h2 : 3 < p.part 0 + p.part 1 := by
    by_contra! he
    have he' := p.decreasing (show (0 : Fin 6) ≤ 1 by decide)
    have hsum : ∑ i : Fin 5, p.part i.succ ≤ 5 * p.part 1 := by
      have hl : ∀ i : Fin 5, p.part i.succ ≤ p.part 1 :=
        fun i => p.decreasing (show (1 : Fin 6) ≤ i.succ from Nat.succ_le_succ (Nat.zero_le _))
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hl i)
    have hw := p.weight
    rw [Fin.sum_univ_succ] at hw
    omega
  have hc : 0 < (Finset.univ.filter (fun i : Fin 6 =>
      i ≤ 1 ∧ p.part i + p.part 1 > 2 + (1 : Fin 6).val - i.val)).card :=
    Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by decide,h2⟩⟩
  unfold pivot
  omega

theorem single_row_values (p : Shape) (h : SingleRow p) :
    p.part 0 = 8 ∧ pivot p 0 = 1 ∧ ∀ i, p.part i ≠ 0 → i = 0 := by
  have hz (i : Fin 5) : p.part i.succ = 0 :=
    Nat.eq_zero_of_le_zero ((p.decreasing (show (1 : Fin 6) ≤ i.succ from
      Nat.succ_le_succ (Nat.zero_le _))).trans
      (show p.part 1 = 0 from h).le)
  have hw := p.weight
  rw [Fin.sum_univ_succ] at hw
  simp only [hz,Finset.sum_const_zero,add_zero] at hw
  refine ⟨hw,?_,?_⟩
  · have he : (Finset.univ.filter (fun i : Fin 6 => i ≤ 0 ∧
        p.part i + p.part 0 > 2 + (0 : Fin 6).val - i.val)) = {0} := by
      ext i
      rw [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · intro hi
        have := hi.2.1
        omega
      · rintro rfl
        exact ⟨Finset.mem_univ _,le_rfl,by simp [hw]⟩
    rw [pivot,he,hw,Finset.card_singleton]
    rfl
  · intro i
    cases i using Fin.cases with
    | zero => exact fun _ => rfl
    | succ i => exact fun e => (e (hz i)).elim

variable {k : Type} [Field k] {q : Form k 15} {f : Frame q 5}

/-- The two properties needed from the flag opposite to the test plane. -/
structure Levels (f : Frame q 5) where
  step : ℕ → Submodule k (Vec k 15)
  mono : Monotone step
  first : step 1 = f.line.val.submodule
  opposite : Disjoint (step 9) f.base.U

def Meets (L : Levels f) (p : Shape) (U : OGr q 6) : Prop :=
  ∀ i : Fin 6, p.part i ≠ 0 →
    i.val + 1 ≤ finrank k (U.U ⊓ L.step (pivot p i) : Submodule k _)

theorem single_iff (L : Levels f) (p : Shape) (h : SingleRow p) (U : OGr q 6) :
    Meets L p U ↔ f.line.val.submodule ≤ U.U := by
  obtain ⟨hp,hi,hs⟩ := single_row_values p h
  constructor
  · intro hm
    have hr := hm 0 (by omega)
    rw [hi,L.first] at hr
    have e := Submodule.eq_of_le_of_finrank_le
      (inf_le_right : U.U ⊓ f.line.val.submodule ≤ f.line.val.submodule)
      (by rw [f.line.val.finrank_submodule]; exact hr)
    exact e.ge.trans inf_le_left
  · intro he i hn
    rw [hs i hn,hi,L.first,inf_eq_right.mpr he,f.line.val.finrank_submodule]
    decide

theorem excludes (L : Levels f) (p : Shape) (h : ¬ SingleRow p) (U : OGr q 6)
    (hm : Meets L p U) (hr : 5 ≤ finrank k (U.U ⊓ f.base.U : Submodule k _)) : False := by
  let A := U.U ⊓ L.step (pivot p 1)
  let B := U.U ⊓ f.base.U
  have hd : Disjoint A B := L.opposite.mono
    (inf_le_right.trans (L.mono (small_second p h))) inf_le_right
  have hu : finrank k ↥(A ⊔ B : Submodule k _) ≤ 6 :=
    (Submodule.finrank_mono (show A ⊔ B ≤ U.U from sup_le inf_le_left inf_le_left)).trans U.dim.le
  have hs := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hd.eq_bot,finrank_bot,add_zero] at hs
  have ha : 2 ≤ finrank k A := hm 1 h
  change 5 ≤ finrank k B at hr
  omega

#print axioms single_iff
#print axioms excludes
end H4.Orthogonal.BigCell.Schubert
end
