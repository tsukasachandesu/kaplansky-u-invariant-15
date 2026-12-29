import LineCompare
import DoubleTau

/-! A common shift for several independent filtrations. -/
namespace Kap15.Hilbert
open Filter

variable {p q : ℕ → Seq} {d e : ℕ}

theorem tau_eventually (d : ℕ) (h : ∀ i, ∀ᶠ n in atTop, p n i = q n i) :
    ∀ᶠ n in atTop, tau d (p n) = tau d (q n) := by
  induction d generalizing p q with
  | zero => exact h 0
  | succ d ih =>
    have hr (i) : ∀ᶠ n in atTop, diff (p n) i = diff (q n) i := by
      filter_upwards [h i,h (i+1)] with n hn hm
      rw [diff_apply,diff_apply,hn,hm]
    filter_upwards [h 0,ih (p := fun n => diff (p n)) (q := fun n => diff (q n)) hr] with n hn hm
    rw [tau_succ,tau_succ,hn,hm]

theorem Uniform.on_diag (hp : Uniform d p) (hq : Uniform e q)
    (he : ∀ j, ∀ᶠ i in atTop, p i j = q i j) :
    ∀ᶠ n in atTop, p n n = q n n := by
  obtain ⟨N,hN⟩ := (hp.subtract hq).next
  filter_upwards [eventually_ge_atTop N] with i hi
  have h0 : Lead 0 (fun l => p l i - q l i) 0 := (he i).mono fun _ h => sub_eq_zero.mpr h
  exact sub_eq_zero.mp (h0.at_range (e := max d e + 1) (N := N)
    (by omega) (fun l hl => hN l hl i hi) i hi)

theorem Uniform.of_value (hp : Uniform d p) (l : ℕ) :
    Uniform d (fun i j => value l (fun m => p m j) i) := by
  induction l generalizing p with
  | zero => exact hp
  | succ l ih =>
    have hg : Uniform d (fun i j => p (i+1) j - p i j) := by
      simpa only [max_self] using (hp.translate 1).subtract hp
    have hm := (hp.scale (2^(l+1))).subtract (ih hg)
    rw [max_self] at hm
    have eq : (fun i j => value (l+1) (fun m => p m j) i) =
        (fun i j => 2^(l+1) * p i j - value l (fun m => p (m+1) j - p m j) i) := by
      funext i j
      unfold value
      rw [tau_succ]
      simp only [diff_apply, Nat.add_zero, Nat.add_assoc]
      rfl
    rw [eq]
    exact hm

theorem tau_scale_left (d : ℕ) (c : ℤ) (f : Seq) :
    tau d (fun n => c * f n) = c * tau d f :=
  map_smul (tau d) c f

theorem tau_lift {r : ℕ → Seq} {c : ℤ}
    (h : ∀ i, ∀ᶠ n in atTop, p n i = c * r n i) :
    ∀ᶠ n in atTop, tau d (p n) = c * tau d (r n) := by
  filter_upwards [tau_eventually (p := p) (q := fun n i => c * r n i) d h] with n hn
  exact hn.trans (tau_scale_left d c (r n))

#print axioms Uniform.of_value
end Kap15.Hilbert
