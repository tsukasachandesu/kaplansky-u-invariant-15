import TailControl

/-! Descending an eventual congruence on the polynomial range of a sequence. -/
namespace Kap15.Hilbert
open Filter
variable {d N : ℕ} {f r : Seq} {k : ℤ}

/-- The shifted numerator at the negative unit. -/
def value (d : ℕ) (f : Seq) (n : ℕ) := tau d (fun i => f (n+i))

theorem value_sum (h : delta (d+1) f N = 0) :
    value d f N + value d f (N+1) = 2^(d+1)*f N := by
  have hr := tau_adjacent d (fun i => f (N+i))
  simp only [delta_shift, Nat.add_zero, h, mul_zero, add_zero] at hr
  unfold value
  rw [← map_add]
  have he : (fun i => f (N+i)) + (fun i => f (N+1+i)) =
      (fun i => f (N+i) + f (N+(i+1))) := by
    funext i
    rw [Pi.add_apply, show N+1+i = N+(i+1) by omega]
  rw [he]
  exact hr

theorem value_descent (hp : ∀ i ≥ N, delta (d+1) f i = 0)
    (he : ∀ᶠ i in atTop, 2^(d+1) ∣ k * value d f i) :
    2^(d+1) ∣ k * value d f N := by
  obtain ⟨i, hi, hN⟩ := (he.and (eventually_ge_atTop N)).exists
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction l with
  | zero => exact hi
  | succ l ih =>
    apply ih
    have eq := value_sum (hp (N+l) (by omega))
    have t : (2:ℤ)^(d+1) ∣ k * (value d f (N+l) + value d f (N+l+1)) := by
      rw [eq]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [mul_add] at t
    exact (dvd_add_left hi).mp t

theorem exact_range (h : Lead d f k) (hr : PolyTail r) (m : ℤ)
    (hn : ∀ i, 0 ≤ r i) (hb : ∀ i, r i ≤ 16384*m*f i)
    (hdiv : ∀ i, 16384 ∣ r i)
    (he : ∀ᶠ i in atTop, 16384*m*f (i+1) = r i + r (i+1)) :
    ∀ᶠ i in atTop, 2^(d+1) ∣ m * value d f i := by
  have hz := Lead.of_zero_bound hr _ (tail_iff.mp (h.scale (16384*m)).next)
    hn (Eventually.of_forall hb)
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  obtain ⟨l,hl⟩ := eventually_atTop.mp hz
  refine eventually_atTop.mpr ⟨max n l + 1, ?_⟩
  rintro (_ | i) hi
  · omega
  have hv : delta (d+1) (fun j => r (i+j)) 0 = 0 := by
    simpa only [delta_shift, Nat.add_zero] using hl i (by omega)
  have hi' : ∀ j, 16384*m*f (i+1+j) = r (i+j) + r (i+(j+1)) := by
    intro j
    rw [show i+1+j=i+j+1 by omega]
    exact hn (i+j) (by omega)
  have hh := tau_of_exact d (16384*m) (fun j => f (i+1+j)) (fun j => r (i+j)) hi' hv
  obtain ⟨w,hw⟩ := hdiv i
  simp only [Nat.add_zero, hw] at hh
  unfold value
  refine ⟨w, ?_⟩
  apply mul_left_cancel₀ (show (16384:ℤ) ≠ 0 by decide)
  rw [← mul_assoc, hh]
  ring

end Kap15.Hilbert
