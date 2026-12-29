import PolyLead

/-!
# The two affine polynomial filtrations in a generic line comparison

We use the forward difference convention. For d + 1 variables the d-th
difference of the dimension of the piece of order n equals n + d + 1.
-/

noncomputable section
namespace Kap15.Section
open Submodule Hilbert Hilbert.Graded
open scoped Pointwise

variable {F R : Type} [Field F] [CommRing R] [Algebra F R]

structure LinearGrowth (V : Submodule F R) (deg : R → ℕ) (d : ℕ) : Prop where
  fg : V.FG
  one : 1 ≤ V
  mul : ∀ {p q}, p ≠ 0 → q ≠ 0 → deg (p*q) = deg p + deg q
  mem : ∀ {p n}, p ∈ V ^ n ↔ deg p ≤ n
  size : ∀ n, delta d (growth V) n = (n : ℤ) + d + 1

namespace Multi
open MvPolynomial

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem piece_exact (F : Type) [Field F] {s : Finset ι} {d : ℕ} (hs : s.card = d+1)
    (n : ℕ) : delta d (growth (pieces F s)) n = (n : ℤ) + d + 1 := by
  classical
  induction d generalizing s n with
  | zero =>
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    rw [delta_zero,Nat.cast_zero,add_zero]
    induction n with
    | zero =>
      simp only [growth,pow_zero,dim_one,Nat.cast_zero,zero_add]
    | succ n ih =>
      have h := diff_pieces (F := F) (s := ∅) (i := i) (by simp) n
      have h1 : pieces F (∅ : Finset ι) = 1 := by simp [pieces]
      rw [diff_apply,h1,show growth (1 : Submodule F (MvPolynomial ι F)) (n+1) = 1 by
        rw [growth,one_pow,dim_one]] at h
      change growth (pieces F {i}) (n+1) - growth (pieces F {i}) n = 1 at h
      omega
  | succ d ih =>
    obtain ⟨t,i,hi,rfl⟩ := (Finset.card_pos.mp (by omega : 0 < s.card)).exists_cons_eq
    rw [Finset.card_cons] at hs
    rw [Finset.cons_eq_insert,delta_succ,show diff (growth (pieces F (insert i t))) =
      (fun m => growth (pieces F t) (1+m)) from funext fun m =>
        (diff_pieces hi m).trans (congrArg _ (Nat.add_comm m 1)),delta_shift,ih (by omega)]
    omega

theorem product_piece (u : ι →₀ ℕ) (s : Finset ι) :
    ∏ i ∈ s, (X i : MvPolynomial ι F) ^ u i ∈ pieces F Finset.univ ^ (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
    exact ⟨1,map_one C⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add]
    exact mul_mem_mul ((pieces F _).pow_mem_pow (pieces_X (Finset.mem_univ i)) _) ih

set_option maxHeartbeats 650000 in
theorem piece_mem {n : ℕ} {p : MvPolynomial ι F} :
    p ∈ pieces F Finset.univ ^ n ↔ p.totalDegree ≤ n := by
  classical
  let V := pieces F (Finset.univ : Finset ι)
  have h1 : V ≤ restrictTotalDegree ι F 1 := by
    rw [show V = pieces F _ by rfl,pieces,Submodule.one_eq_span]
    refine sup_le (span_le.mpr (Set.singleton_subset_iff.mpr ?_)) (span_le.mpr ?_)
    · simp [mem_restrictTotalDegree]
    · rintro _ ⟨i,_,rfl⟩
      simp [mem_restrictTotalDegree]
  constructor
  · intro hp
    induction n generalizing p with
    | zero =>
      rw [pow_zero,Submodule.one_eq_span,mem_span_singleton] at hp
      obtain ⟨c,rfl⟩ := hp
      rw [Algebra.smul_def,mul_one]
      exact le_of_eq (totalDegree_C c)
    | succ n ih =>
      rw [pow_succ] at hp
      refine Submodule.mul_induction_on hp ?_ ?_
      · exact fun x hx y hy => (totalDegree_mul _ _).trans
          (Nat.add_le_add (ih hx) ((mem_restrictTotalDegree _ _ _).mp (h1 hy)))
      · exact fun x y hx hy => (totalDegree_add _ _).trans (max_le hx hy)
  · intro hp
    have h : restrictTotalDegree ι F n ≤ V^n := by
      rw [restrictTotalDegree,restrictSupport_eq_span,span_le]
      rintro _ ⟨u,hu,rfl⟩
      change monomial u (1 : F) ∈ V ^ n
      rw [monomial_eq,map_one,one_mul]
      exact power_grows (pieces_one (F := F) (Finset.univ : Finset ι))
        (show (∑ i ∈ u.support, u i) ≤ n from hu) (product_piece (F := F) u u.support)
    exact h ((mem_restrictTotalDegree _ _ _).mpr hp)

theorem poly (F : Type) [Field F] {d : ℕ} (h : Fintype.card ι = d+1) :
    LinearGrowth (pieces F (Finset.univ : Finset ι)) totalDegree d :=
  ⟨pieces_fg _,pieces_one _,fun hp hq => totalDegree_mul_of_isDomain hp hq,
    piece_mem,piece_exact _ (by simpa using h)⟩

end Multi

namespace Single
open Polynomial

def coord (F : Type) [Field F] : Submodule F F[X] := span F {1,X}

theorem one_coord (F : Type) [Field F] : 1 ≤ coord F := by
  rw [Submodule.one_eq_span]
  exact span_mono (by simp)

theorem lt_degrees {p : F[X]} {n : ℕ} (hn : 0 < n) :
    p.degree < ↑n ↔ p.natDegree < n := by
  by_cases hp : p = 0
  · simp [hp,hn]
  · exact (natDegree_lt_iff_degree_lt hp).symm

theorem coord_pow (F : Type) [Field F] (n : ℕ) : coord F ^ n = degreeLT F (n+1) := by
  classical
  have h1 : coord F ≤ degreeLT F 2 := by
    rw [coord,span_le]
    rintro _ (rfl|h)
    · simp [mem_degreeLT]
    · rw [Set.mem_singleton_iff.mp h]
      simp [mem_degreeLT]
  apply le_antisymm
  · intro p hp
    rw [mem_degreeLT,lt_degrees (Nat.succ_pos _),Nat.lt_succ_iff]
    induction n generalizing p with
    | zero =>
      rw [pow_zero,Submodule.one_eq_span,mem_span_singleton] at hp
      obtain ⟨c,rfl⟩ := hp
      rw [Algebra.smul_def,mul_one,algebraMap_eq,natDegree_C]
    | succ n ih =>
      rw [pow_succ] at hp
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro x hx y hy
        have hy' := h1 hy
        rw [mem_degreeLT,lt_degrees (by decide : 0 < 2)] at hy'
        exact (natDegree_mul_le).trans (Nat.add_le_add (ih hx) (by omega))
      · exact fun x y hx hy => natDegree_add_le_of_degree_le hx hy
  · rw [degreeLT_eq_span_X_pow,span_le]
    rintro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have hx : X ∈ coord F := subset_span (by simp)
    exact power_grows (one_coord F) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      ((coord F).pow_mem_pow hx i)

theorem poly (F : Type) [Field F] :
    LinearGrowth (coord F) natDegree 0 := by
  refine ⟨fg_span (by simp),one_coord _,fun hp hq => natDegree_mul hp hq,?_,?_⟩
  · intro p n
    rw [coord_pow,mem_degreeLT,lt_degrees (Nat.succ_pos _),Nat.lt_succ_iff]
  · intro n
    rw [delta_zero,growth,coord_pow,dim,(degreeLTEquiv F _).finrank_eq,Module.finrank_pi]
    simp

end Single
end Kap15.Section
#print axioms Kap15.Section.Multi.poly
#print axioms Kap15.Section.Single.poly
