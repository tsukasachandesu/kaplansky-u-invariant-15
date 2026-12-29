import PairVanish
import GeneralCut4
import SpinBalancedN

/-! The same dimension comparison with a variable bound on the polynomial degree. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F L R : Type} [Field F] [CharZero F] [Field L] [Algebra F L]
    [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    {B : R →ₗ[F] R →ₗ[F] F} {g : R →ₗ[F] L} {V : Submodule F L} {D : ℕ}

theorem pair_choiceN {good : R → R → Prop}
    (hr : D+2 ≤ finrank F R) (hs : ∀ v w, B v w = B w v)
    (hn : ∀ v, (∀ w, B v w = 0) → v = 0)
    (hv : V.FG) (hg : TailDeg D (growth V))
    (h : Reduction V g.range) (hle : g.range ≤ V)
    (hp : ∀ᶠ v in general F R, ∀ᶠ w in general F R, good v w) :
    ∃ v w, good v w ∧ ∃ (S : Type) (_ : AddCommGroup S) (_ : Module F S)
      (_ : FiniteDimensional F S) (j : S →ₗ[F] R), finrank F R ≤ finrank F S + 2 ∧
      (∀ r, B v (j r) = 0) ∧ (∀ r, B w (j r) = 0) ∧
      (∀ r, (∀ t, B (j r) (j t) = 0) → r = 0) ∧ Reduction V (g.comp j).range := by
  obtain ⟨v,hv₀,hrv,hpv⟩ := ((nonisotropic_generic (by omega) hs hn).and
    ((general_cutN hv hg (by omega) g h hle B hn).and hp)).exists
  let A := LinearMap.ker (B v)
  let T := LinearMap.BilinForm.restrict B A
  have ht : ∀ u z, T u z = T z u := fun u z => hs _ _
  have htn : ∀ u, (∀ z, T u z = 0) → u = 0 := perpendicular_nondeg hs hn hv₀
  have hA : finrank F R ≤ finrank F A + 1 := perpendicular_rank B v
  obtain ⟨p,hsur,hp'⟩ := projection hv₀
  have hle' : (g.comp A.subtype).range ≤ V := by
    rintro _ ⟨u,rfl⟩
    exact hle ⟨u.val,rfl⟩
  obtain ⟨w,hvw,hw₀,hrw⟩ := (hpv.and ((general_surj p hsur).eventually
    ((nonisotropic_generic (show 0 < finrank F A by omega) ht htn).and
    (general_cutN hv hg (show D+1 ≤ finrank F A by omega) _ hrv hle' T htn)))).exists
  let S := LinearMap.ker (T (p w))
  have hS : finrank F A ≤ finrank F S + 1 := perpendicular_rank T (p w)
  refine ⟨v,w,hvw,S,inferInstance,inferInstance,inferInstance,A.subtype.comp S.subtype,
    by omega,fun r => r.val.property,?_,perpendicular_nondeg ht htn hw₀,hrw⟩
  intro r
  have he : B (p w).val r.val.val = 0 := r.property
  rw [hp' w,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    show B v r.val.val = 0 from r.val.property,smul_zero,sub_zero] at he
  exact he


variable {M : Type} [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M] {Y : Bool → ℕ → Submodule F M}

set_option maxHeartbeats 1200000 in
theorem pair_defectN (hv : V.FG) (hg : TailDeg D (growth V))
    (hy : ∀ s i, Y s i = V^i • Y s 0) (hfg : ∀ s, (Y s 0).FG) (k : ℕ) :
    ∀ {R : Type} [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    {B : R →ₗ[F] R →ₗ[F] F} {g : R →ₗ[F] L} {C : R → R → Bool → End L M}
    {Z : Bool → ℕ → Submodule F M} {c : ℤ},
    2*k+D+1 ≤ finrank F R → (∀ v w, B v w = B w v) →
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
    obtain ⟨v,w,⟨hv',hw'⟩,S,_,_,_,j,hr',h₁,h₂,h₃,h₄⟩ := pair_choiceN
      (show D+2 ≤ finrank F R by omega) hs hn hv hg h hle
      ((reg false |>.and (reg true)).mono fun _ hx => hx.1.and hx.2)
    have hr₁ := hz.recursion hc hY true hv'
    have hr₂ := hz.recursion hc hY false hw'
    obtain ⟨ht',he'⟩ := smaller_pair (u := defect Y (enlarge Y Z (C v w)) true)
      (v := defect Y (enlarge Y Z (C v w)) false) ht he hr₁ hr₂
    have hj : (g.comp j).range ≤ V := by
      rintro _ ⟨r,rfl⟩
      exact hle ⟨j r,rfl⟩
    have eq := ih (B := B.compl₁₂ j j) (show 2*k+D+1 ≤ finrank F S by omega)
      (fun _ _ => hs _ _) h₃ h₄ hj (hc.restrict j) (hz.enlarge hc hcY h₁ h₂) ht' he'
    omega

theorem pair_balanceN (hl : D ≤ 5) : PairBalanceN D F L := by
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
  have ht : TailDeg D (defect Y Z true + defect Y Z false) := by
    have h := (tail_iff.mp (hd true)).add (tail_iff.mp (hd false))
    rw [add_zero] at h
    apply tail_iff.mpr
    exact h.congr fun n => by simp only [Pi.add_apply,de]
  let d : Seq := fun n => dim (Y true n) - dim (Y false n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd'
  have hD := const_tail (f := d) (n := N) (fun i hi => sub_eq_zero.mpr (hN i hi))
  have h : d N = 0 := by
    have hr' : 2*D+D+1 ≤ finrank F (Fin 16 → F) := by simp; omega
    apply pair_defectN hv hg hy hfg D hr' hs hn h0 he.le hc hz ht
    filter_upwards [eventually_ge_atTop N] with n hn'
    rw [de,de]
    exact hD n hn'
  filter_upwards [eventually_ge_atTop N] with n hn'
  exact Int.ofNat_inj.mp (sub_eq_zero.mp ((hD n hn').trans h))

#print axioms pair_balanceN
end Kap15.Hilbert
