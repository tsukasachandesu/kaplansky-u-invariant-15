import Uniform

/-! Ordering and leading terms for integer sequences which eventually have vanishing differences. -/
namespace Kap15.Hilbert
open Filter

def PolyTail (f : Seq) := ∃ d, TailDeg d f

def Lead (d : ℕ) (f : Seq) (a : ℤ) := ∀ᶠ i in atTop, delta d f i = a

variable {d e : ℕ} {f g : Seq} {a b : ℤ}

theorem tail_iff : TailDeg d f ↔ Lead d f 0 := eventually_atTop.symm

theorem delta_next_value (d : ℕ) (f : Seq) (i : ℕ) :
    delta (d+1) f i = delta d f (i+1) - delta d f i := by
  rw [← diff_delta, diff_apply]

theorem shift_event {p : ℕ → Prop} (hp : ∀ᶠ i in atTop, p i) (k : ℕ) :
    ∀ᶠ i in atTop, p (k+i) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp hp
  exact eventually_atTop.mpr ⟨n, fun i hi => hn _ (by omega)⟩

theorem Lead.next (h : Lead d f a) : TailDeg (d+1) f := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  exact ⟨n, fun i hi => by rw [delta_next_value, hn _ (by omega), hn _ hi, sub_self]⟩

theorem TailDeg.mono (h : TailDeg d f) (he : d ≤ e) : TailDeg e f := by
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ e _ ih => exact (tail_iff.mp ih).next

theorem Lead.sub (h : Lead d f a) (h' : Lead d g b) : Lead d (f-g) (a-b) := by
  unfold Lead at *
  filter_upwards [h,h'] with i hi hi'
  rw [map_sub, Pi.sub_apply, hi, hi']

theorem Lead.scale (h : Lead d f a) (r : ℤ) : Lead d (fun i => r * f i) (r*a) := by
  change Lead d (r • f) (r*a)
  unfold Lead at *
  filter_upwards [h] with i hi
  rw [map_smul, Pi.smul_apply, hi, smul_eq_mul]

theorem Lead.shift (h : Lead d f a) (n : ℕ) : Lead d (fun i => f (n+i)) a := by
  unfold Lead
  simp only [delta_shift]
  exact shift_event h n

theorem Lead.poly (h : Lead d f a) : PolyTail f := ⟨_,h.next⟩

theorem TailDeg.poly (h : TailDeg d f) : PolyTail f := ⟨_,h⟩

theorem PolyTail.sub (hf : PolyTail f) (hg : PolyTail g) : PolyTail (f-g) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  exact ((tail_iff.mp (hd.mono (le_max_left d e))).sub
    (tail_iff.mp (he.mono (le_max_right d e)))).poly

theorem PolyTail.difference (h : PolyTail f) : PolyTail (Hilbert.diff f) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d, show TailDeg (d+1) f from hd.mono (Nat.le_succ d)⟩

theorem const_tail {n : ℕ} (h : ∀ i ≥ n, diff f i = 0) : ∀ i ≥ n, f i = f n := by
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    exact (sub_eq_zero.mp (h k hk)).trans ih

theorem TailDeg.exists_lead (h : TailDeg (d+1) f) : ∃ a, Lead d f a := by
  obtain ⟨n,hn⟩ := h
  exact ⟨delta d f n, eventually_atTop.mpr ⟨n,
    const_tail (f := delta d f) (fun i hi => by rw [diff_delta, hn _ hi])⟩⟩

theorem diff_pos (h : ∀ᶠ i in atTop, 0 < diff f i) : ∀ᶠ i in atTop, 0 < f i := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  have hg : ∀ i ≥ n, f n + (i : ℤ) ≤ f i + n := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      have hp := hn i hi
      rw [diff_apply] at hp
      omega
  refine eventually_atTop.mpr ⟨n + (f n).natAbs + 1, ?_⟩
  intro i hi
  have := hg i (by omega)
  omega

theorem diff_neg (h : ∀ᶠ i in atTop, diff f i < 0) : ∀ᶠ i in atTop, f i < 0 := by
  have h' : ∀ᶠ i in atTop, 0 < diff (-f) i := by
    filter_upwards [h] with i hi
    simpa only [map_neg,Pi.neg_apply,neg_pos] using hi
  simpa only [Pi.neg_apply,neg_pos] using diff_pos h'

theorem PolyTail.sign (h : PolyTail f) :
    (∀ᶠ i in atTop, 0 < f i) ∨ (∀ᶠ i in atTop, f i = 0) ∨ (∀ᶠ i in atTop, f i < 0) := by
  obtain ⟨d,hd⟩ := h
  induction d generalizing f with
  | zero => exact Or.inr (Or.inl (tail_iff.mp hd))
  | succ d ih =>
    rcases ih (f := diff f) hd with hp | hz | hn
    · exact Or.inl (diff_pos hp)
    · obtain ⟨n,hn⟩ := eventually_atTop.mp hz
      have eq := const_tail hn
      rcases lt_trichotomy 0 (f n) with h|h|h
      · exact Or.inl (eventually_atTop.mpr ⟨n, fun i hi => (eq i hi).symm ▸ h⟩)
      · exact Or.inr (Or.inl (eventually_atTop.mpr ⟨n, fun i hi => (eq i hi).trans h.symm⟩))
      · exact Or.inr (Or.inr (eventually_atTop.mpr ⟨n, fun i hi => (eq i hi).symm ▸ h⟩))
    · exact Or.inr (Or.inr (diff_neg hn))

theorem PolyTail.nonneg (h : PolyTail f) (hp : ∀ᶠ i in atTop, 0 ≤ f i) (k : ℕ) :
    ∀ᶠ i in atTop, 0 ≤ delta k f i := by
  induction k generalizing f with
  | zero => exact hp
  | succ k ih =>
    apply ih h.difference
    rcases h.difference.sign with h₁ | h₁ | h₁
    · exact h₁.mono fun _ => le_of_lt
    · exact h₁.mono fun _ h => h.ge
    · obtain ⟨i,hi,hj⟩ := (hp.and (diff_neg h₁)).exists
      exact (not_lt.mpr hi hj).elim

theorem compare (hf : PolyTail f) (hg : PolyTail g) (h : ∀ᶠ i in atTop, f i ≤ g i) (k : ℕ) :
    ∀ᶠ i in atTop, delta k f i ≤ delta k g i := by
  have ht := (hg.sub hf).nonneg (h.mono fun _ h => sub_nonneg.mpr h) k
  simpa only [map_sub,Pi.sub_apply,sub_nonneg] using ht

theorem squeeze (hf : Lead d f a) (hg : PolyTail g) {u : Seq} (hu : Lead d u a)
    (l : ∀ᶠ i in atTop, f i ≤ g i) (r : ∀ᶠ i in atTop, g i ≤ u i) :
    Lead d g a := by
  unfold Lead
  filter_upwards [hf,hu,compare hf.poly hg l d, compare hg hu.poly r d] with i hi hj hk hl
  omega

end Kap15.Hilbert
