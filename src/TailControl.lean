import Tail

/-! Shift and degree estimates used to compare ranks. -/
namespace Kap15.Hilbert
open Filter

variable {f g : Seq} {d e N : ℕ} {a b : ℤ}

theorem Lead.add (h : Lead d f a) (h' : Lead d g b) : Lead d (f+g) (a+b) := by
  unfold Lead at *
  filter_upwards [h,h'] with i hi hi'
  rw [map_add, Pi.add_apply, hi, hi']

theorem PolyTail.add (hf : PolyTail f) (hg : PolyTail g) : PolyTail (f+g) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  exact ((tail_iff.mp (hd.mono (le_max_left d e))).add
    (tail_iff.mp (he.mono (le_max_right d e)))).poly

theorem Lead.of_shift (n : ℕ) (h : Lead d (fun i => f (n+i)) a) : Lead d f a := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨n+N, ?_⟩
  intro i hi
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
  rw [← delta_shift]
  exact hN i (by omega)

theorem Lead.one_more (h : Lead d (diff f) a) : Lead (d+1) f a := h

theorem Lead.eventually_congr (h : Lead d f a) (he : ∀ᶠ i in atTop, f i = g i) :
    Lead d g a := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  unfold Lead
  filter_upwards [h, eventually_ge_atTop n] with i hi hn'
  exact (delta_tail (d := d) (n := i) (fun j hj => hn j (hn'.trans hj))).symm.trans hi

theorem Lead.congr (h : Lead d f a) (he : ∀ i, f i = g i) : Lead d g a := by
  rwa [← funext he]

theorem Lead.unique (h : Lead d f a) (h' : Lead d f b) : a = b := by
  obtain ⟨_, x, y⟩ := (h.and h').exists
  exact x.symm.trans y

theorem Lead.positive_compare (h : Lead d f a) (h' : Lead d g b)
    (he : ∀ᶠ i in atTop, f i ≤ g i) : a ≤ b := by
  obtain ⟨_, x, y, z⟩ := (h.and (h'.and (compare h.poly h'.poly he d))).exists
  exact x ▸ y ▸ z

theorem Lead.shift_sum (h : Lead d f a) (k : ℕ) :
    Lead d (fun i => f (i+k)) a := (h.shift k).congr (fun i => by rw [Nat.add_comm k])

theorem Lead.of_zero_bound (hg : PolyTail g) (u : Seq) (hu : Lead d u 0)
    (l : ∀ i, 0 ≤ g i) (r : ∀ᶠ i in atTop, g i ≤ u i) : Lead d g 0 := by
  apply squeeze (f := 0) _ hg hu (Eventually.of_forall l) r
  exact Eventually.of_forall fun i => by simp

theorem Lead.at_range (h : Lead d f a) (he : d+1 ≤ e) (hp : ∀ i ≥ N, delta e f i = 0) :
    ∀ i ≥ N, delta d f i = a := by
  induction e, he using Nat.le_induction with
  | base =>
    have hc := const_tail (f := delta d f) (n := N)
      (fun i hi => by rw [diff_delta, hp _ hi])
    obtain ⟨i, hi, hei⟩ := (h.and (eventually_ge_atTop N)).exists
    exact fun j hj => (hc j hj).trans ((hc i hei).symm.trans hi)
  | succ e he ih =>
    have h0 : ∀ i ≥ N, delta e f i = 0 := by
      have hc := const_tail (f := delta e f) (n := N)
        (fun i hi => by rw [diff_delta, hp _ hi])
      have hz := tail_iff.mp (h.next.mono he)
      obtain ⟨i, hi, hei⟩ := (hz.and (eventually_ge_atTop N)).exists
      exact fun j hj => (hc j hj).trans ((hc i hei).symm.trans hi)
    exact ih h0

end Kap15.Hilbert
