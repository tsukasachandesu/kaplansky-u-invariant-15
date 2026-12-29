import Mathlib

/-!
# Two Hilbert function congruences in dimensions fourteen and thirteen

The operator tau is the numerator of the Hilbert series at -1, computed
from the eventual finite differences. The row and column evaluations
commute even before assuming any polynomial degree bound.
-/

namespace Kap15.Hilbert

abbrev Seq := ℕ → ℤ

def diff : Seq →ₗ[ℤ] Seq where
  toFun f n := f (n+1) - f n
  map_add' f g := by ext i; simp; abel
  map_smul' r f := by ext i; simp [mul_sub]

@[simp] theorem diff_apply (f : Seq) (n : ℕ) :
    diff f n = f (n + 1) - f n := rfl

def initial : Seq →ₗ[ℤ] ℤ where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tau : ℕ → Seq →ₗ[ℤ] ℤ
  | 0 => initial
  | d + 1 => ((2 : ℤ)^(d+1)) • initial - (tau d).comp diff

@[simp] theorem tau_zero (f : Seq) : tau 0 f = f 0 := rfl

theorem tau_succ (d : ℕ) (f : Seq) :
    tau (d+1) f = 2^(d+1) * f 0 - tau d (diff f) := rfl

def delta : ℕ → Seq →ₗ[ℤ] Seq
  | 0 => LinearMap.id
  | d+1 => (delta d).comp diff

@[simp] theorem delta_zero (f : Seq) : delta 0 f = f := rfl

theorem delta_succ (d : ℕ) (f : Seq) : delta (d+1) f = delta d (diff f) := rfl

theorem diff_delta (d : ℕ) (f : Seq) : diff (delta d f) = delta (d+1) f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => exact ih (diff f)

theorem diff_inside (b : Seq →ₗ[ℤ] ℤ) (P : ℕ → Seq) :
    diff (fun i => b (P i)) = fun i => b (P (i+1) - P i) := by
  ext i
  exact (map_sub b _ _).symm

theorem tau_commute (d : ℕ) (b : Seq →ₗ[ℤ] ℤ) (P : ℕ → Seq) :
    tau d (fun i => b (P i)) = b (fun j => tau d (fun i => P i j)) := by
  induction d generalizing P with
  | zero => rfl
  | succ d ih =>
    rw [tau_succ, diff_inside, ih]
    exact (map_sub b (((2:ℤ)^(d+1)) • P 0)
      (fun j => tau d (fun i => (P (i+1) - P i) j)) |>.trans
        (by rw [map_smul]; rfl)).symm

theorem delta_commute (d : ℕ) (b : Seq →ₗ[ℤ] ℤ) (P : ℕ → Seq) (k : ℕ) :
    delta d (fun i => b (P i)) k = b (fun j => delta d (fun i => P i j) k) := by
  induction d generalizing P with
  | zero => rfl
  | succ d ih =>
    rw [delta_succ, diff_inside]
    exact ih (fun i => P (i+1) - P i)

theorem tau_mod_two (d : ℕ) (f : Seq) {h : ℤ} (hf : ∀ n, h ∣ f n) :
    2*h ∣ tau d f - (-1)^d * delta d f 0 := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    rw [tau_succ, delta_succ, pow_succ (-1 : ℤ)]
    have ht : 2*h ∣ 2^(d+1) * f 0 := mul_dvd_mul (dvd_pow_self _ (by omega)) (hf 0)
    have h' := ih (diff f) (fun n => dvd_sub (hf (n+1)) (hf n))
    rw [show (2^(d+1)*f 0 - tau d (diff f)) - (-1)^d * (-1) * delta d (diff f) 0 =
      2^(d+1)*f 0 - (tau d (diff f) - (-1)^d * delta d (diff f) 0) by ring]
    exact dvd_sub ht h'

theorem tau_const (d : ℕ) (a : ℤ) : tau d (fun _ => a) = 2^d * a := by
  cases d with
  | zero => simp
  | succ d =>
    rw [tau_succ, show diff (fun _ => a) = 0 by ext; simp, map_zero, sub_zero]

theorem tau_affine (d : ℕ) (u v : ℤ) :
    tau (d+1) (fun n => u + n * v) = 2^(d+1) * u - 2^d * v := by
  rw [tau_succ, show diff (fun n => u + n * v) = fun _ => v by ext; simp; ring, tau_const]
  simp

/-- The two successive images of an exact linear complex give this sum. -/
theorem tau_adjacent (d : ℕ) (r : Seq) :
    tau d (fun i => r i + r (i+1)) = 2^(d+1) * r 0 + (-1)^d * delta (d+1) r 0 := by
  induction d generalizing r with
  | zero => simp [delta_succ]; ring
  | succ d ih =>
    rw [tau_succ, show diff (fun i => r i + r (i+1)) =
        (fun i => diff r i + diff r (i+1)) by ext; simp; abel,
      ih, delta_succ (d+1), pow_succ (-1:ℤ), pow_succ (2:ℤ) (d+1)]
    simp only [diff_apply]
    ring

theorem tau_of_exact (d : ℕ) (k : ℤ) (f r : Seq)
    (he : ∀ i, k * f i = r i + r (i+1)) (hp : delta (d+1) r 0 = 0) :
    k * tau d f = 2^(d+1) * r 0 := by
  have eq : k • f = (fun i => r i + r (i+1)) := funext he
  change k • tau d f = _
  rw [← map_smul, eq, tau_adjacent, hp, mul_zero, add_zero]

theorem delta_tau (d e : ℕ) (P : ℕ → Seq) (g : Seq) (w : ℤ)
    (he : ∀ m, delta d (fun i => P i m) 0 = g m) (hw : tau e g = w) :
    delta d (fun n => tau e (P n)) 0 = w :=
  (delta_commute d (tau e) P 0).trans ((congrArg (tau e) (funext he)).trans hw)

/-- A putative rational map from the sixteen-form to the fifteen-form
would produce these four constraints on a single table of dimensions. -/
theorem obstruction (P : ℕ → Seq)
    (ha : ∀ m, 16384 ∣ tau 13 (P m))
    (hb : ∀ n, 16384 ∣ tau 14 (fun m => P m n))
    (base : ∀ n, delta 14 (fun m => P m n) 0 = 2)
    (c r : ℤ) (fiber : ∀ m, delta 13 (P m) 0 = 2*c + m*(4*r)) : False := by
  have hx := tau_mod_two 14 (fun m => tau 13 (P m)) ha
  have hy := tau_mod_two 13 (fun n => tau 14 (fun m => P m n)) hb
  rw [delta_commute 14 (tau 13) P 0, show (fun n => delta 14 (fun m => P m n) 0) =
    (fun _ => (2:ℤ)) from funext base, tau_const, tau_commute 14 (tau 13) P] at hx
  have e : delta 13 (fun n => tau 14 (fun m => P m n)) 0 =
      2^14 * (2*c) - 2^13 * (4*r) :=
    delta_tau 13 14 (fun n m => P m n) (fun m => 2*c + m*(4*r)) _
      fiber (tau_affine 13 (2*c) (4*r))
  rw [e] at hy
  generalize tau 13 (fun n => tau 14 (fun m => P m n)) = u at hx hy
  norm_num at hx hy
  omega

end Kap15.Hilbert
