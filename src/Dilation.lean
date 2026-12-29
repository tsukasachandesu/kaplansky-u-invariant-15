import TailControl

/-! Growth in the diagonal direction bounds the generic fiber by a linear polynomial. -/
namespace Kap15.Hilbert
open Filter
variable {d k : ℕ} {f g r : Seq} {a : ℤ}

theorem Lead.stride (h : Lead d f a) (hk : 0 < k) :
    Lead d (fun n => f (k*n)) ((k : ℤ)^d * a) := by
  induction d generalizing f with
  | zero =>
    obtain ⟨n, hn⟩ := eventually_atTop.mp h
    rw [pow_zero, one_mul]
    exact eventually_atTop.mpr ⟨n, fun i hi => hn (k*i) (hi.trans (Nat.le_mul_of_pos_left i hk))⟩
  | succ d ih =>
    have step (b : ℕ) : Lead d (fun n => f (k*n+b) - f (k*n)) (b * ((k:ℤ)^d * a)) := by
      induction b with
      | zero =>
        simp only [Nat.add_zero, sub_self, Nat.cast_zero, zero_mul]
        exact Eventually.of_forall fun i => by
          change delta d (0 : Seq) i = 0
          rw [map_zero]; rfl
      | succ b hb =>
        have h' := ih ((show Lead d (diff f) a from h).shift_sum b)
        rw [Nat.cast_succ,add_mul,one_mul]
        apply (hb.add h').congr
        intro i
        rw [Pi.add_apply, diff_apply, ← Nat.add_assoc]
        abel
    apply Lead.one_more
    rw [pow_succ',mul_assoc]
    apply (step k).congr
    intro i
    rw [diff_apply,Nat.mul_succ]

theorem Lead.times_arg (h : Lead d f a) :
    Lead (d+1) (fun i => i * f i) (((d:ℤ)+1)*a) := by
  induction d generalizing f with
  | zero =>
    apply Lead.one_more
    obtain ⟨n,hn⟩ := eventually_atTop.mp h
    refine eventually_atTop.mpr ⟨n, fun i hi => ?_⟩
    rw [delta_zero,diff_apply,Nat.cast_succ, show f (i+1) = a from hn _ (by omega),
      show f i = a from hn _ hi]
    ring
  | succ d ih =>
    apply Lead.one_more
    have h1 := ih (f := diff f) h
    rw [Nat.cast_succ, add_mul, one_mul]
    apply (h1.add (h.shift_sum 1)).congr
    intro i
    rw [Pi.add_apply, diff_apply, diff_apply, Nat.cast_succ]
    ring

theorem eventual_square (h : ∀ᶠ i in atTop, 0 < delta 2 r i) :
    ∀ᶠ i : ℕ in atTop, (i:ℤ)*i ≤ 3 * r i := by
  let t : Seq := fun i => 3 * r i - (i:ℤ)*i
  have ht : ∀ᶠ i in atTop, 0 < diff (diff t) i := by
    filter_upwards [h] with i hi
    change 0 < diff (diff r) i at hi
    simp only [t,diff_apply,Nat.cast_add, Nat.cast_one] at hi ⊢
    nlinarith
  exact (diff_pos (diff_pos ht)).mono fun i hi => (sub_pos.mp hi).le

theorem fiber_bound (hf : Lead 13 f 2) (hg : Lead 14 g 2)
    (hr : PolyTail r) (hf0 : ∀ i, 0 ≤ f i) (hr0 : ∀ i, 0 ≤ r i)
    (hk : 0 < k) (hl : ∀ i, r i * f i ≤ g (k*i)) :
    TailDeg 2 r := by
  have hpoly : PolyTail (delta 2 r) := hr.difference.difference
  rcases hpoly.sign with p | z | n
  · have hx := hf.times_arg.times_arg
    have hy := tail_iff.mp (((hg.stride hk).scale 3).next)
    have hcomp : ∀ᶠ i : ℕ in atTop, (i:ℤ) * (i * f i) ≤ 3 * g (k*i) := by
      filter_upwards [eventual_square p] with i hi
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hi (hf0 i)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hl i) (by decide))
    have h := hx.positive_compare hy hcomp
    norm_num at h
  · exact tail_iff.mpr z
  · obtain ⟨i,hi,hj⟩ := (n.and (hr.nonneg (Eventually.of_forall hr0) 2)).exists
    exact (not_lt.mpr hj hi).elim

theorem linear_region (h : TailDeg 2 r) (hr : ∀ i, 0 ≤ r i) :
    ∃ (k N : ℕ), ∀ n ≥ N, r (n+1) = r n + k := by
  obtain ⟨a,ha⟩ := TailDeg.exists_lead (d := 1) h
  obtain ⟨i,hi,hj⟩ := (ha.and (h.poly.nonneg (Eventually.of_forall hr) 1)).exists
  have ha0 : 0 ≤ a := hi ▸ hj
  obtain ⟨n,hn⟩ := eventually_atTop.mp ha
  refine ⟨a.toNat,n,fun i h => ?_⟩
  have hh : r (i+1) - r i = a := hn i h
  omega

end Kap15.Hilbert
