import PairQuotient
import SpinBalanced

/-!
The sum of the two dimensions loses one degree each time we divide by
a regular operator. The constant difference doubles. After three steps
the sum vanishes, forcing the difference to vanish as well.
-/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F L M : Type} [Field F] [CharZero F] [Field L] [Algebra F L]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M] [FiniteDimensional L M]
    {V : Submodule F L} {Y Z : Bool → ℕ → Submodule F M}

theorem smaller_pair {k : ℕ} {a b u v : Seq} {c : ℤ}
    (ht : TailDeg (k+1) (a+b))
    (hc : ∀ᶠ n in atTop, a n - b n = c)
    (hu : ∀ᶠ n in atTop, u (n+1) = a (n+1) - b n)
    (hv : ∀ᶠ n in atTop, v (n+1) = b (n+1) - a n) :
    TailDeg k (u+v) ∧ ∀ᶠ n in atTop, u n - v n = 2*c := by
  constructor
  · have he : Lead k (diff (a+b)) 0 := tail_iff.mp ht
    apply tail_iff.mpr
    apply Lead.of_shift 1
    apply he.eventually_congr
    filter_upwards [hu,hv] with n hn hn'
    simp only [diff_apply,Pi.add_apply,Nat.add_comm 1 n,hn,hn']
    ring
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and (hu.and hv))
    refine eventually_atTop.mpr ⟨N+1,?_⟩
    rintro (_ | n) hn
    · omega
    obtain ⟨h1,h2,h3⟩ := hN n (by omega)
    have h4 := (hN (n+1) (by omega)).1
    omega

set_option maxHeartbeats 1200000 in
theorem pair_defect (hv : V.FG) (hg : TailDeg 3 (growth V))
    (hy : ∀ s i, Y s i = V^i • Y s 0) (hfg : ∀ s, (Y s 0).FG) (k : ℕ) :
    ∀ {R : Type} [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    {B : R →ₗ[F] R →ₗ[F] F} {g : R →ₗ[F] L} {C : R → R → Bool → End L M}
    {Z : Bool → ℕ → Submodule F M} {c : ℤ},
    2*k+4 ≤ finrank F R → (∀ v w, B v w = B w v) →
    (∀ v, (∀ w, B v w = 0) → v = 0) →
    Reduction V g.range → g.range ≤ V → PairAction B g C Y → Invariant V C Y Z →
    TailDeg k (defect Y Z true + defect Y Z false) →
    (∀ᶠ n in atTop, defect Y Z true n - defect Y Z false n = c) → c = 0 := by
  have hY (s n) : (Y s n).FG := by rw [hy]; exact finite_action (hv.pow n) (hfg _)
  have hcY (s) : Coherent V (Y s) := by
    rw [show Y s = fun n => V^n • Y s 0 from funext (hy s)]
    exact coherent_powers _ _
  induction k with
  | zero =>
    intro R _ _ _ B g C Z c _ _ _ _ _ _ hz ht he
    obtain ⟨n,hn,hn'⟩ := ((tail_iff.mp ht).and he).exists
    have pos (s) : 0 ≤ defect Y Z s n := by
      letI := Module.Finite.iff_fg.mpr (hY s n)
      exact sub_nonneg.mpr (Int.ofNat_le.mpr (Submodule.finrank_mono (hz.le s n)))
    simp only [delta_zero,Pi.add_apply] at hn
    have h1 := pos true
    have h2 := pos false
    omega
  | succ k ih =>
    intro R _ _ _ B g C Z c hr hs hn h hle hc hz ht he
    have reg (s) : ∀ᶠ v in general F R, ∀ᶠ w in general F R,
        EventuallyRegular (Y s) (Z s) (pairScalar B g v w) := by
      rw [show Y s = fun n => V^n • Y s 0 from funext (hy s)]
      apply pair_regular (by omega) hs hn h hle hv (hfg s) (hz.coh s)
      intro n
      exact (hz.le s n).trans (hy s n).le
    obtain ⟨v,w,⟨hv',hw'⟩,S,_,_,_,j,hr',h₁,h₂,h₃,h₄⟩ := pair_choice
      (show 5 ≤ finrank F R by omega) hs hn hv hg h hle
      ((reg false |>.and (reg true)).mono fun _ hx => hx.1.and hx.2)
    have hr₁ := hz.recursion hc hY true hv'
    have hr₂ := hz.recursion hc hY false hw'
    obtain ⟨ht',he'⟩ := smaller_pair (u := defect Y (enlarge Y Z (C v w)) true)
      (v := defect Y (enlarge Y Z (C v w)) false) ht he hr₁ hr₂
    have hj : (g.comp j).range ≤ V := by
      rintro _ ⟨r,rfl⟩
      exact hle ⟨j r,rfl⟩
    have eq := ih (B := B.compl₁₂ j j) (show 2*k+4 ≤ finrank F S by omega)
      (fun _ _ => hs _ _) h₃ h₄ hj (hc.restrict j) (hz.enlarge hc hcY h₁ h₂) ht' he'
    omega

theorem pair_balance : PairBalance F L := by
  intro M _ _ _ _ _ B g C Y V hv hg hr hs hn he hc hy hfg hd hd'
  let Z : Bool → ℕ → Submodule F M := fun _ _ => ⊥
  have hz : Invariant V C Y Z := by
    refine ⟨fun s n => ?_, fun s n => bot_le,?_⟩
    · simp [Z]
    · intro v w s n z h
      simp [Z] at h
      simp [h,Z]
  have h0 : Reduction V g.range := by
    refine ⟨0,?_⟩
    simp [he]
  have de (s n) : defect Y Z s n = dim (Y s n) := by simp [defect,Z,dim]
  have ht : TailDeg 3 (defect Y Z true + defect Y Z false) := by
    have h := (tail_iff.mp (hd true)).add (tail_iff.mp (hd false))
    rw [add_zero] at h
    apply tail_iff.mpr
    exact h.congr fun n => by simp only [Pi.add_apply,de]
  let d : Seq := fun n => dim (Y true n) - dim (Y false n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd'
  have hD := const_tail (f := d) (n := N) (fun i hi => sub_eq_zero.mpr (hN i hi))
  have h : d N = 0 := by
    apply pair_defect hv hg hy hfg 3 hr hs hn h0 he.le hc hz ht
    filter_upwards [eventually_ge_atTop N] with n hn'
    rw [de,de]
    exact hD n hn'
  filter_upwards [eventually_ge_atTop N] with n hn'
  exact Int.ofNat_inj.mp (sub_eq_zero.mp ((hD n hn').trans h))

#print axioms pair_balance
end Kap15.Hilbert
