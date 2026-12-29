import RelativeCut
import ResidualRegular
import SpinBalancedN14
/-! Use the order of the residual module at each successive cut.
With r cuts still required it is enough to keep 2r+1 directions. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F L R : Type} [Field F] [CharZero F] [Field L] [Algebra F L]
    [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    {B : R →ₗ[F] R →ₗ[F] F} {g : R →ₗ[F] L} {V : Submodule F L} {D : ℕ}

section
variable {M : Type} [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M] {U : Bool → Submodule F M} {Z : Bool → ℕ → Submodule F M}
    {f : Seq}

theorem both_cuts (hv : V.FG) (hu : ∀ s, (U s).FG)
    (hz : ∀ s, Coherent V (Z s)) (hle : ∀ s n, Z s n ≤ V^n • U s)
    (hf : ∀ s n, dim (V^n • U s) - dim (Z s n) ≤ f n)
    (hg : TailDeg D f) (hR : D+1 ≤ finrank F R) (g : R →ₗ[F] L)
    (h : ∀ s, ReductionOn V g.range (U s) (Z s)) (hgV : g.range ≤ V)
    (B : R →ₗ[F] R →ₗ[F] F) (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∀ᶠ v in general F R, ∀ s, ReductionOn V (g.comp (B v).ker.subtype).range (U s) (Z s) := by
  apply Filter.eventually_all.mpr
  intro s
  exact general_cut_on hv (hu s) (hz s) (hle s) (hf s) hg hR g (h s) hgV B hn

theorem pair_choice_on {good : R → R → Prop}
    (hr : D+2 ≤ finrank F R) (hs : ∀ v w, B v w = B w v)
    (hn : ∀ v, (∀ w, B v w = 0) → v = 0)
    (hv : V.FG) (hu : ∀ s, (U s).FG)
    (hz : ∀ s, Coherent V (Z s)) (hZX : ∀ s n, Z s n ≤ V^n • U s)
    (hf : ∀ s n, dim (V^n • U s) - dim (Z s n) ≤ f n)
    (hg : TailDeg D f)
    (h : ∀ s, ReductionOn V g.range (U s) (Z s)) (hle : g.range ≤ V)
    (hp : ∀ᶠ v in general F R, ∀ᶠ w in general F R, good v w) :
    ∃ v w, good v w ∧ ∃ (S : Type) (_ : AddCommGroup S) (_ : Module F S)
      (_ : FiniteDimensional F S) (j : S →ₗ[F] R), finrank F R ≤ finrank F S + 2 ∧
      (∀ r, B v (j r) = 0) ∧ (∀ r, B w (j r) = 0) ∧
      (∀ r, (∀ t, B (j r) (j t) = 0) → r = 0) ∧ ∀ s, ReductionOn V (g.comp j).range (U s) (Z s) := by
  obtain ⟨v,hv₀,hrv,hpv⟩ := ((nonisotropic_generic (by omega) hs hn).and
    ((both_cuts hv hu hz hZX hf hg (by omega) g h hle B hn).and hp)).exists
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
    (both_cuts hv hu hz hZX hf hg (show D+1 ≤ finrank F A by omega) _ hrv hle' T htn)))).exists
  let S := LinearMap.ker (T (p w))
  have hS : finrank F A ≤ finrank F S + 1 := perpendicular_rank T (p w)
  refine ⟨v,w,hvw,S,inferInstance,inferInstance,inferInstance,A.subtype.comp S.subtype,
    by omega,fun r => r.val.property,?_,perpendicular_nondeg ht htn hw₀,hrw⟩
  intro r
  have he : B (p w).val r.val.val = 0 := r.property
  rw [hp' w,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    show B v r.val.val = 0 from r.val.property,smul_zero,sub_zero] at he
  exact he



end
variable {M : Type} [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M] {Y : Bool → ℕ → Submodule F M}

set_option maxHeartbeats 1200000 in
theorem pair_defect_on (hv : V.FG)
    (hy : ∀ s i, Y s i = V^i • Y s 0) (hfg : ∀ s, (Y s 0).FG) (k : ℕ) :
    ∀ {R : Type} [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    {B : R →ₗ[F] R →ₗ[F] F} {g : R →ₗ[F] L} {C : R → R → Bool → End L M}
    {Z : Bool → ℕ → Submodule F M} {c : ℤ},
    2*k+1 ≤ finrank F R → (∀ v w, B v w = B w v) →
    (∀ v, (∀ w, B v w = 0) → v = 0) →
    (∀ s, ReductionOn V g.range (Y s 0) (Z s)) → g.range ≤ V → PairAction B g C Y → Invariant V C Y Z →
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
      let := Module.Finite.iff_fg.mpr (hY s n)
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
      apply pair_regular_on (by omega) hs hn (h s) hle hv (hfg s) (hz.coh s)
      intro n
      exact (hz.le s n).trans (hy s n).le
    have hle' (s n) : Z s n ≤ V^n • Y s 0 := (hz.le s n).trans (hy s n).le
    have htop (s n) : dim (V^n • Y s 0) - dim (Z s n) ≤
        (defect Y Z true + defect Y Z false) n := by
      have pos (t) : 0 ≤ defect Y Z t n := by
        have := Module.Finite.iff_fg.mpr (hY t n)
        exact sub_nonneg.mpr (Int.ofNat_le.mpr (Submodule.finrank_mono (hz.le t n)))
      rw [← hy s n,Pi.add_apply]
      change defect Y Z s n ≤ _
      cases s
      · exact le_add_of_nonneg_left (pos true)
      · exact le_add_of_nonneg_right (pos false)
    obtain ⟨v,w,⟨hv',hw'⟩,S,_,_,_,j,hr',h₁,h₂,h₃,h₄⟩ := pair_choice_on
      (show (k+1)+2 ≤ finrank F R by omega) hs hn hv hfg hz.coh hle' htop ht h hle
      ((reg false |>.and (reg true)).mono fun _ hx => hx.1.and hx.2)
    have hr₁ := hz.recursion hc hY true hv'
    have hr₂ := hz.recursion hc hY false hw'
    obtain ⟨ht',he'⟩ := smaller_pair (u := defect Y (enlarge Y Z (C v w)) true)
      (v := defect Y (enlarge Y Z (C v w)) false) ht he hr₁ hr₂
    have hj : (g.comp j).range ≤ V := by
      rintro _ ⟨r,rfl⟩
      exact hle ⟨j r,rfl⟩
    have eq := ih (B := B.compl₁₂ j j) (show 2*k+1 ≤ finrank F S by omega)
      (fun _ _ => hs _ _) h₃ (fun s => (h₄ s).mono le_sup_left) hj (hc.restrict j) (hz.enlarge hc hcY h₁ h₂) ht' he'
    omega


theorem pair_balance_rank (hr : 2*D+1 ≤ finrank F R) :
  ∀ {M : Type} [AddCommGroup M] [Module F M] [Module L M]
    [IsScalarTower F L M] [FiniteDimensional L M]
    {B : R →ₗ[F] R →ₗ[F] F} {g : R →ₗ[F] L}
    {C : R → R → Bool → End L M}
    {Y : Bool → ℕ → Submodule F M} {V : Submodule F L},
    V.FG → TailDeg D (growth V) → (∀ v w, B v w = B w v) → (∀ v, (∀ w, B v w = 0) → v = 0) →
    g.range = V → PairAction B g C Y →
    (∀ s i, Y s i = V^i • Y s 0) → (∀ s, (Y s 0).FG) →
    (∀ s, TailDeg D (fun n => dim (Y s n))) →
    (∀ᶠ n in atTop, dim (Y true (n+1)) - dim (Y false (n+1)) =
      dim (Y true n) - dim (Y false n)) →
    ∀ᶠ n in atTop, finrank F (Y true n) = finrank F (Y false n) := by
  intro M _ _ _ _ _ B g C Y V hv _ hs hn he hc hy hfg hd hd'
  let Z : Bool → ℕ → Submodule F M := fun _ _ => ⊥
  have hz : Invariant V C Y Z := by
    refine ⟨fun s n => ?_, fun s n => bot_le,?_⟩
    · simp [Z]
    · intro v w s n z h
      simp [Z] at h
      simp [h,Z]
  have h0 (s : Bool) : ReductionOn V g.range (Y s 0) (Z s) := by
    apply Eventually.of_forall
    intro n
    rw [he,pow_succ',Graded.mul_action]
    exact le_sup_left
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
    apply pair_defect_on hv hy hfg D hr hs hn h0 he.le hc hz ht
    filter_upwards [eventually_ge_atTop N] with n hn'
    rw [de,de]
    exact hD n hn'
  filter_upwards [eventually_ge_atTop N] with n hn'
  exact Int.ofNat_inj.mp (sub_eq_zero.mp ((hD n hn').trans h))


theorem pair_balance_seven (hl : D ≤ 7) : PairBalanceN D F L := by
  intro M _ _ _ _ _ B g C Y V hv hg _ hs hn he hc hy hfg hd hd'
  exact pair_balance_rank (show 2*D+1 ≤ finrank F (Fin 16 → F) by simp; omega)
    hv hg hs hn he hc hy hfg hd hd'

theorem pair_balance_six (hl : D ≤ 6) : PairBalanceN14 D F L := by
  intro M _ _ _ _ _ B g C Y V hv hg _ hs hn he hc hy hfg hd hd'
  exact pair_balance_rank (show 2*D+1 ≤ finrank F (Fin 14 → F) by simp; omega)
    hv hg hs hn he hc hy hfg hd hd'

#print axioms pair_balance_seven
#print axioms pair_balance_six

end Kap15.Hilbert
end
