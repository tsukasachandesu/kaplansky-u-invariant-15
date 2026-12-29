import GrowthParity

/-! Integrality, omitting one factor of two from the parity assertion. -/
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

def WeakSection (k : ℕ) (f : Seq) : Prop :=
  ∀ᶠ i in atTop, (2:ℤ)^k ∣ value k f i

variable {f g : Seq} {k l : ℕ}

theorem weak_iff_diff : WeakSection (k+1) f ↔ EvenSection k (diff f) := by
  have he (i : ℕ) : ((2:ℤ)^(k+1) ∣ value (k+1) f i) ↔
      ((2:ℤ)^(k+1) ∣ value k (diff f) i) := by
    unfold value
    rw [tau_succ,show diff (fun n => f (i+n)) =
      (fun n => diff f (i+n)) by ext n; simp only [diff_apply,Nat.add_assoc]]
    exact dvd_sub_right (dvd_mul_right _ _)
  exact ⟨fun h => h.mono fun i hi => (he i).mp hi,fun h => h.mono fun i hi => (he i).mpr hi⟩

theorem WeakSection.next_iff (h : TailDeg (k+1) f) :
    WeakSection (k+1) f ↔ WeakSection k f := by
  have he : ∀ᶠ i in atTop, ((2:ℤ)^(k+1) ∣ value (k+1) f i) ↔
      ((2:ℤ)^k ∣ value k f i) := by
    filter_upwards [tail_iff.mp h] with i hi
    unfold value
    rw [tau_raise,delta_shift,Nat.add_zero i,hi,mul_zero,add_zero,pow_succ' (2:ℤ) k]
    exact mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)
  exact ⟨fun hh => (he.and hh).mono fun _ u => u.1.mp u.2,
    fun hh => (he.and hh).mono fun _ u => u.1.mpr u.2⟩

theorem WeakSection.change_order (h : TailDeg (k+1) f) (hl : k ≤ l) :
    WeakSection l f ↔ WeakSection k f := by
  induction l,hl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    exact (WeakSection.next_iff (h.mono (Nat.succ_le_succ hl))).trans ih

theorem WeakSection.lower (h : WeakSection l f) (hd : TailDeg (k+1) f) (hl : k ≤ l) :
    WeakSection k f := (WeakSection.change_order hd hl).mp h

variable {F K T : Type} [Field F] [Field K] [Field T] {n : ℕ}

/-- Divisibility for the filtered coordinate spaces of families of dimension at most k. -/
def WeakParity (k : ℕ) (a : Fin n → F) : Prop :=
  ∀ (T : Type) [Field T] [Algebra F T] (x : Fin n → T), x ≠ 0 →
    (∑ i, algebraMap F T (a i) * x i ^ 2) = 0 →
    ∀ (U : Submodule F T), U.FG → TailDeg (k+1) (sectionDim (space F x) U) →
      WeakSection k (sectionDim (space F x) U)

theorem WeakParity.lower {a : Fin n → F} (h : WeakParity l a) (hl : k ≤ l) :
    WeakParity k a := by
  intro T _ _ x hx he U hu hd
  exact (h T x hx he U hu (hd.mono (Nat.succ_le_succ hl))).lower hd hl

end Kap15.Hilbert
