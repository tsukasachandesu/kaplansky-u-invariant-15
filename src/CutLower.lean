import GridCuts
import MixedEstimate

/-! A large forward difference can be bounded by a single diagonal section.
All the inequalities used here are uniform in the second degree. -/
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {m d k : ℕ} {f g : Seq}

theorem lower_on_tail (h : ∀ i ≥ m, 0 ≤ diff f i) : ∀ i ≥ m, f m ≤ f i := by
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih => exact ih.trans (sub_nonneg.mp (h i hi))

theorem growth_from_diff (h0 : 0 ≤ f m) (h : ∀ i ≥ m, 0 ≤ delta 2 f i)
    (n : ℕ) : (n:ℤ)*diff f m ≤ f (m+n) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have he := lower_on_tail (f := diff f) h (m+n) (Nat.le_add_right m n)
    rw [Nat.cast_succ,add_mul,one_mul,←Nat.add_assoc]
    rw [diff_apply f (m+n)] at he
    omega

theorem growth_from_cuts (h : ∀ j ≤ d+1, ∀ i ≥ m, 0 ≤ delta j f i)
    (n : ℕ) : (n:ℤ)^d * delta d f m ≤ f (m+d*n) := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    have h1 := ih (f := diff f) (fun j hj => h (j+1) (by omega))
    have h2 := growth_from_diff (m := m+d*n) (f := f)
      (h 0 (by omega) _ (by omega)) (fun i hi => h 2 (by omega) i (by omega)) n
    rw [pow_succ',mul_assoc,delta_succ,Nat.succ_mul,←Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2

theorem remove_power {r : Seq} (hg : TailDeg (k+d) g) (hr : PolyTail r)
    (hl : ∀ᶠ n in atTop, 0 ≤ r n)
    (hb : ∀ᶠ n : ℕ in atTop, (n:ℤ)^d * r n ≤ g n) : TailDeg k r := by
  have hpoly (j : ℕ) : PolyTail (delta j r) := by
    induction j with
    | zero => exact hr
    | succ j ih =>
      rw [←diff_delta]
      exact ih.difference
  have hs := (hpoly k).sign
  rcases hs with p|z|neg
  · let c := (k.factorial : ℤ)+1
    have he : ∀ᶠ i : ℕ in atTop, (i:ℤ)^(k+d) ≤ c * g i := by
      filter_upwards [power_lower p,hb] with i hi hh
      rw [pow_add,mul_comm ((i:ℤ)^k)]
      exact (mul_le_mul_of_nonneg_left hi (by positivity : (0:ℤ) ≤ (i:ℤ)^d)).trans
        (by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left hh (by positivity))
    have hu := (CutN.pow_lead (k+d)).positive_compare ((tail_iff.mp hg).scale c) he
    rw [mul_zero] at hu
    have hp : 0 < ((k+d).factorial : ℤ) := by positivity
    exact (not_lt.mpr hu hp).elim
  · exact tail_iff.mpr z
  · obtain ⟨i,hi,hj⟩ := (neg.and (hr.nonneg hl k)).exists
    exact (not_lt.mpr hj hi).elim

variable {F T : Type} [Field F] [Infinite F] [Field T] [Algebra F T]
    {V W U : Submodule F T}

theorem all_cuts_nonneg (hv : V.FG) (hw : W.FG) (hu : U.FG) (d : ℕ) :
    ∀ᶠ m in atTop, ∀ j ≤ d, ∀ n, 0 ≤ delta j (fun i => dim (V^i * (W^n * U))) m := by
  obtain ⟨s,hs,rfl⟩ := fg_def.mp hv
  obtain ⟨t,ht,rfl⟩ := fg_def.mp hw
  have each (j : ℕ) : ∀ᶠ m in atTop, ∀ n,
      0 ≤ delta j (fun i => dim ((span F s)^i * ((span F t)^n * U))) m := by
    obtain ⟨Z,hz,hz',he⟩ := Grid.cuts hs ht hu j
    filter_upwards [he] with i hi
    intro n
    exact (sub_nonneg.mpr (dim_le (hz' (i+j) n)
      (finite_layer (fg_span hs) (fg_span ht) hu _ _))).trans_eq (hi n)
  induction d with
  | zero => exact (each 0).mono fun m hm j hj => by rwa [Nat.eq_zero_of_le_zero hj]
  | succ d ih =>
    filter_upwards [ih,each (d+1)] with m hm hm'
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|hlt
    · exact hm'
    · exact hm j (by omega)

end Kap15.Hilbert
