import FiberTransfer
import LineReflection

/-!
# Parity for small-dimensional families of points on a quadric

The order of the finite-difference calculation can be raised or lowered
on the range where the Hilbert function is polynomial.
-/
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

def EvenSection (k : ℕ) (f : Seq) : Prop :=
  ∀ᶠ i in atTop, (2:ℤ)^(k+1) ∣ value k f i

variable {f g : Seq} {k l : ℕ}

theorem tau_raise (k : ℕ) (f : Seq) :
    tau (k+1) f = 2*tau k f + (-1:ℤ)^(k+1) * delta (k+1) f 0 := by
  induction k generalizing f with
  | zero =>
    rw [tau_succ,tau_zero,tau_zero,delta_succ,delta_zero]
    ring
  | succ k ih =>
    rw [tau_succ,ih,tau_succ,delta_succ (k+1),pow_succ (-1:ℤ) (k+1),pow_succ (2:ℤ) (k+1)]
    ring

theorem EvenSection.next_iff (h : TailDeg (k+1) f) :
    EvenSection (k+1) f ↔ EvenSection k f := by
  have he : ∀ᶠ i in atTop, ((2:ℤ)^(k+1+1) ∣ value (k+1) f i) ↔
      ((2:ℤ)^(k+1) ∣ value k f i) := by
    filter_upwards [tail_iff.mp h] with i hi
    unfold value
    rw [tau_raise,delta_shift,Nat.add_zero i,hi,mul_zero,add_zero,pow_succ' (2:ℤ) (k+1)]
    exact mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)
  exact ⟨fun hh => (he.and hh).mono fun _ u => u.1.mp u.2,
    fun hh => (he.and hh).mono fun _ u => u.1.mpr u.2⟩

theorem EvenSection.change_order (h : TailDeg (k+1) f) (hl : k ≤ l) :
    EvenSection l f ↔ EvenSection k f := by
  induction l,hl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    exact (EvenSection.next_iff (h.mono (Nat.succ_le_succ hl))).trans ih

theorem EvenSection.lower (h : EvenSection l f) (hd : TailDeg (k+1) f) (hl : k ≤ l) :
    EvenSection k f := (EvenSection.change_order hd hl).mp h

theorem EvenSection.add (hf : EvenSection k f) (hg : EvenSection k g) : EvenSection k (f+g) := by
  filter_upwards [hf,hg] with i hi hj
  have he : value k (f+g) i = value k f i + value k g i :=
    map_add (tau k) (fun n => f (i+n)) (fun n => g (i+n))
  rw [he]
  exact dvd_add hi hj

theorem EvenSection.congr (hf : EvenSection k f) (he : ∀ᶠ i in atTop, f i = g i) :
    EvenSection k g := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  filter_upwards [hf,eventually_ge_atTop N] with i hi hn
  unfold value
  rw [show (fun n => g (i+n)) = fun n => f (i+n) from
    funext fun n => (hN _ (by omega)).symm]
  exact hi

variable {F K T : Type} [Field F] [Field K] [Field T] {n : ℕ}

/-- Divisibility for the filtered coordinate spaces of families of dimension at most k. -/
def GrowthParity (k : ℕ) (a : Fin n → F) : Prop :=
  ∀ (T : Type) [Field T] [Algebra F T] (x : Fin n → T), x ≠ 0 →
    (∑ i, algebraMap F T (a i) * x i ^ 2) = 0 →
    ∀ (U : Submodule F T), U.FG → TailDeg (k+1) (sectionDim (space F x) U) →
      EvenSection k (sectionDim (space F x) U)

theorem GrowthParity.lower {a : Fin n → F} (h : GrowthParity l a) (hl : k ≤ l) :
    GrowthParity k a := by
  intro T _ _ x hx he U hu hd
  exact (h T x hx he U hu (hd.mono (Nat.succ_le_succ hl))).lower hd hl

theorem GrowthParity.aniso {a : Fin n → F} (h : GrowthParity k a) : Aniso a := by
  intro x hx
  by_contra h0
  have hs : space F x = (1 : Submodule F F) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
    change x i ≠ 0 at hi
    have ht : (1 : Submodule F F) = ⊤ := by
      exact eq_top_iff.mpr fun z _ => by
        simpa only [smul_eq_mul,mul_one] using (1 : Submodule F F).smul_mem z
          (Submodule.one_le.mp le_rfl)
    rw [ht]
    refine eq_top_iff.mpr fun z _ => ?_
    have hx' : x i ∈ space F x := subset_span ⟨i,rfl⟩
    simpa only [smul_eq_mul,div_mul_cancel₀ _ hi] using (space F x).smul_mem (z / x i) hx'
  have h1 : sectionDim (space F x) 1 = fun _ => 1 := by
    funext i
    rw [sectionDim,hs,one_pow,mul_one,dim_one]
  have hd : TailDeg 1 (sectionDim (space F x) 1) := by
    rw [h1]
    exact ⟨0, fun i _ => sub_self (1 : ℤ)⟩
  have he := (h.lower (Nat.zero_le _)) F x h0 (by simpa using hx) 1 finite_one hd
  obtain ⟨i,hi⟩ := he.exists
  rw [h1,value,tau_zero] at hi
  norm_num at hi

theorem lift_space [Algebra K T]
    (F : Type) [Field F] [Algebra F K] [Algebra F T] [IsScalarTower F K T]
    {U : Submodule K T} (hu : U.FG) : ∃ A : Submodule F T, A.FG ∧ extend K A = U := by
  obtain ⟨s,hs,rfl⟩ := fg_def.mp hu
  exact ⟨_,fg_span (R := F) hs,span_span_of_tower _ _ _⟩

theorem normalize_section [CharZero F] [Algebra F T] {a : Fin n → F} (ha : Aniso a)
    {x : Fin n → T} (hx : x ≠ 0)
    (he : (∑ i, algebraMap F T (a i) * x i ^ 2) = 0) (j : Fin n) :
    ∃ z : Fin n → T, z j = 1 ∧ (∑ i, algebraMap F T (a i) * z i ^ 2) = 0 ∧
      ∀ U : Submodule F T, sectionDim (space F z) U = sectionDim (space F x) U := by
  obtain ⟨y,hy,hy0,hs⟩ := reflect_span (anisotropic_coeff_ne_zero a ha) (pair_sum_ne ha) he hx j
  let u := (y j)⁻¹
  refine ⟨fun i => u * y i,inv_mul_cancel₀ hy,?_,?_⟩
  · change Subform.Q (fun i => algebraMap F T (a i)) (fun i => u * y i) = 0
    rw [Subform.Qmul,show Subform.Q (fun i => algebraMap F T (a i)) y = 0 from hy0,mul_zero]
  · intro U
    ext i
    unfold sectionDim space dim
    rw [line_scale_rank (inv_ne_zero hy),hs]

end Kap15.Hilbert
