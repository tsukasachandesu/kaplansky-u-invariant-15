import AlgebraUniform
import WeakParity

/-! Make a line comparison uniform in both indices; cancel the doubled term. -/
namespace Kap15.Hilbert
open Filter

variable {p q : ℕ → Seq} {f g r : Seq} {d k e : ℕ}

theorem Uniform.scale (h : Uniform d p) (a : ℤ) :
    Uniform d (fun i j => a * p i j) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun i hi j hj => ?_⟩
  change delta d (a • (fun m => p m j : Seq)) i = _
  rw [map_smul,Pi.smul_apply,hM _ hi _ hj,smul_zero]

theorem Uniform.translate (h : Uniform d p) (n : ℕ) :
    Uniform d (fun i j => p (i+n) j) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun i hi j hj => ?_⟩
  rw [show (fun i => p (i+n) j) = (fun i => p (n+i) j) by ext; rw [Nat.add_comm]]
  rw [delta_shift d (fun i => p i j),hM _ (by omega) j hj]

theorem Uniform.cut (h : Uniform d p) (l : ℕ) :
    Uniform d (fun i j => delta l (fun m => p m j) i) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    have he : (fun i j => delta (l+1) (fun m => p m j) i) =
        (fun i j => delta l (fun m => p m j) (i+1) - delta l (fun m => p m j) i) :=
      funext fun i => funext fun j => delta_next_value l _ i
    rw [he]
    simpa only [max_self] using (ih.translate 1).subtract ih

theorem Uniform.agreement (hp : Uniform d p) (hq : Uniform e q)
    (he : ∀ j, ∀ᶠ i in atTop, p i j = q i j) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop, p i j = q i j := by
  obtain ⟨N,hN⟩ := (hp.subtract hq).next
  filter_upwards [eventually_ge_atTop N] with i hi
  filter_upwards [eventually_ge_atTop N] with j hj
  have h0 : Lead 0 (fun l => p l j - q l j) 0 := (he j).mono fun _ h => sub_eq_zero.mpr h
  exact sub_eq_zero.mp (h0.at_range (e := max d e + 1) (N := N)
    (by omega) (fun l hl => hN l hl j hj) i hi)

theorem Uniform.line_compare (hp : Uniform d p) (hq : Uniform e q)
    (l : ℕ) (he : ∀ j, ∀ᶠ i in atTop, delta l (fun m => p m j) i = 2 * q (i+l) j - f j) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop, delta l (fun m => p m j) i = 2 * q (i+l) j - f j := by
  have hc : Uniform 1 (fun _ => f) := ⟨0,fun _ _ _ _ => sub_self _⟩
  exact (hp.cut l).agreement (((hq.translate l).scale 2).subtract hc) he

theorem degree_line (hg : TailDeg k g) (hf : TailDeg k f)
    (he : ∀ᶠ j in atTop, g j = 2 * r j - f j) : TailDeg k r := by
  have hh := (tail_iff.mp hg).add (tail_iff.mp hf)
  rw [add_zero] at hh
  have h : Lead k ((2:ℤ) • r) 0 := hh.eventually_congr (he.mono fun i hi => by
    rw [Pi.add_apply,hi,sub_add_cancel,Pi.smul_apply,smul_eq_mul])
  apply tail_iff.mpr
  filter_upwards [h] with i hi
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (by decide)

theorem cancel_line (hg : EvenSection k g) (hr : WeakSection k r)
    (he : ∀ᶠ j in atTop, g j = 2 * r j - f j) : EvenSection k f := by
  have h : EvenSection k ((2:ℤ) • r - g) := by
    filter_upwards [hg,hr] with i hi hj
    have hd : (2:ℤ)^(k+1) ∣ (2:ℤ)*value k r i := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ hj
    change _ ∣ tau k ((2:ℤ) • (fun n => r (i+n) : Seq) - (fun n => g (i+n)))
    rw [map_sub,map_smul,smul_eq_mul]
    exact dvd_sub hd hi
  exact h.congr (he.mono fun n hn => by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hn,sub_sub_cancel])

end Kap15.Hilbert
