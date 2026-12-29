import SpinBalancedN
import BalancedN14

/-! The two half-spin images for rank fourteen. -/

namespace Kap15.Hilbert
open Module Filter Kap15.Hilbert.Graded Spin
open scoped Pointwise TensorProduct

section
variable {F L W : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup W] [Module F W] {b : Fin 14 → F} {c : F}
    {P Q : Fin 14 → End F W}

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem spin_action14 (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0)
    (hp : ∀ i, P i * Q i = algebraMap F (End F W) (c*b i))
    (hq : ∀ i, Q i * P i = algebraMap F (End F W) (c*b i))
    (hp' : ∀ i j, i ≠ j → P i * Q j + P j * Q i = 0)
    (hq' : ∀ i j, i ≠ j → Q i * P j + Q j * P i = 0)
    (x : Fin 14 → L) (U : Submodule F L) :
    ∃ (B : (Fin 14 → F) →ₗ[F] (Fin 14 → F) →ₗ[F] F) (g : (Fin 14 → F) →ₗ[F] L)
      (C : (Fin 14 → F) → (Fin 14 → F) → Bool → End L (L ⊗[F] W)),
    (∀ v w, B v w = B w v) ∧ (∀ v, (∀ w, B v w = 0) → v = 0) ∧
    g.range = Submodule.span F (Set.range x) ∧ PairAction B g C (imageLayer14 P Q x U) := by
  let a := fun i => c*b i
  let V := Submodule.span F (Set.range x)
  let B := form a
  let g := evalAt a x
  let A (s : Bool) := if s then P else Q
  let C v w s := differential (A (!s)) (tangent g v w)
  have ha (i) : a i ≠ 0 := mul_ne_zero hc (hb i)
  have hg : g.range = V := evalAt_range ha x
  have diag (s : Bool) : ∀ i, A s i * A (!s) i = algebraMap F (End F W) (c*b i) := by
    cases s
    · exact hq
    · exact hp
  have anti (s : Bool) : ∀ i j, i ≠ j → A s i * A (!s) j + A s j * A (!s) i = 0 := by
    cases s
    · exact hq'
    · exact hp'
  refine ⟨B,g,C,form_symm _,form_nd ha,hg,?_⟩
  constructor
  · intro v w s n z hz
    have hy (i) : tangent g v w i ∈ V := hg ▸ tangent_mem g v w i
    have hvw : (∑ i, algebraMap F L (b i) * x i * tangent g v w i) = 0 :=
      tangent_x hc b x v w
    have h := diff_orth (diag (!s)) (anti (!s)) hvw
    rw [Bool.not_not] at h
    change differential (A (!s)) (tangent g v w) z ∈
      (layer W (V^(n+1)*U)).map ((differential (A (!s)) x).restrictScalars F)
    rw [pow_succ',mul_assoc]
    change z ∈ (layer W (V^n*U)).map ((differential (A s) x).restrictScalars F) at hz
    exact diff_moves_image (V := V) (U := V^n*U) (p := A (!s)) (q := A s)
      (x := x) (y := tangent g v w) (w := z) hy h hz
  · intro v w s z
    unfold C
    rw [Bool.not_not]
    have h := diff_norm (diag s) (anti s) (tangent g v w)
    rw [tangent_self] at h
    exact DFunLike.congr_fun h z
  · intro v w r t hvr hvt hwr hwt s z
    unfold C
    rw [Bool.not_not]
    have h := diff_orth (diag s) (anti s)
      (tangent_orth hc b g v w r t hvr hvt hwr hwt)
    exact DFunLike.congr_fun h z
end

section
variable {F L W : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup W] [Module F W] {V U : Submodule F L} {d : ℕ}

variable (P Q : Fin 14 → End F W) (x : Fin 14 → L)

theorem imageLayer14_pow (U : Submodule F L) (s : Bool) (n : ℕ) :
    imageLayer14 P Q x U s n =
      (Submodule.span F (Set.range x))^n • imageLayer14 P Q x U s 0 := by
  unfold imageLayer14
  rw [layer_action,map_action,pow_zero,one_mul]

variable [FiniteDimensional F W]

theorem imageLayer14_fg (hu : U.FG) (s : Bool) : (imageLayer14 P Q x U s 0).FG := by
  unfold imageLayer14
  rw [pow_zero,one_mul]
  exact (layer_fg W U hu).map _

theorem imageLayer14_growth (hu : U.FG)
    (h : TailDeg d (sectionDim (Submodule.span F (Set.range x)) U)) (s : Bool) :
    TailDeg d (fun n => dim (imageLayer14 P Q x U s n)) := by
  let V := Submodule.span F (Set.range x)
  have hv : V.FG := Submodule.fg_span (Set.finite_range x)
  have hp : PolyTail (fun n => dim (imageLayer14 P Q x U s n)) := by
    have e : (fun n => dim (imageLayer14 P Q x U s n)) =
        (fun n : ℕ => dim (V^n • imageLayer14 P Q x U s 0)) :=
      funext fun n => congrArg dim (imageLayer14_pow P Q x U s n)
    rw [e]
    exact Graded.power_degrees hv (imageLayer14_fg P Q x hu s)
  have hu' := (tail_iff.mp h).scale (finrank F W)
  rw [mul_zero] at hu'
  refine tail_iff.mpr (Lead.of_zero_bound hp _ hu' (fun _ => Int.natCast_nonneg _)
    (Eventually.of_forall ?_))
  intro n
  have hn := (hv.pow n).mul hu
  have : Module.Finite F (layer W (V^n*U)) := Module.Finite.iff_fg.mpr (layer_fg W _ hn)
  let f := (differential (if s then P else Q) x).restrictScalars F
  have he := Submodule.finrank_map_le f (layer W (V^n*U))
  rw [layer_dim W _ hn] at he
  change (finrank F ((layer W (V^n*U)).map f) : ℤ) ≤
    (finrank F W : ℤ) * (finrank F (V^n*U) : ℤ)
  exact_mod_cast he
end

section
variable {F L W : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {b : Fin 14 → F} {c : F} {P Q : Fin 14 → End F W} {U : Submodule F L}

theorem imageLayer14_sum [NeZero (2 : F)] (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0)
    (hp : ∀ i, P i * Q i = algebraMap F (End F W) (c*b i))
    (hq : ∀ i, Q i * P i = algebraMap F (End F W) (c*b i))
    (hp' : ∀ i j, i ≠ j → P i * Q j + P j * Q i = 0)
    (hq' : ∀ i j, i ≠ j → Q i * P j + Q j * P i = 0)
    (x : Fin 14 → L) (hx : (∑ i, algebraMap F L (b i) * x i^2) = 0) (hu : U.FG) :
    ∀ᶠ n in atTop, dim (imageLayer14 P Q x U true (n+1)) + dim (imageLayer14 P Q x U false n) =
      dim (layer W ((Submodule.span F (Set.range x))^(n+1)*U)) := by
  let V := Submodule.span F (Set.range x)
  let f := (differential P x).restrictScalars F
  let g := (differential Q x).restrictScalars F
  have hv : V.FG := Submodule.fg_span (Set.finite_range x)
  obtain ⟨N,hN⟩ := shift_kernel V hv (layer_fg W U hu) (differential P x)
  refine eventually_atTop.mpr ⟨N,?_⟩
  intro n hn
  have key : layer W (V^(n+1)*U) ⊓ LinearMap.ker f = (layer W (V^n*U)).map g := by
    apply le_antisymm
    · rw [layer_action,hN n hn,← layer_action]
      exact paired_diff_kernel hc hb hq hq' x _
    · rw [pow_succ',mul_assoc]
      exact paired_diff_image hp hp' x hx _
  change dim ((layer W (V^(n+1)*U)).map f) + dim ((layer W (V^n*U)).map g) =
    dim (layer W (V^(n+1)*U))
  rw [← key]
  exact rank_nullity f _ (layer_fg W _ ((hv.pow _).mul hu))

theorem imageLayer14_shift [NeZero (2 : F)] (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0)
    (hp : ∀ i, P i * Q i = algebraMap F (End F W) (c*b i))
    (hq : ∀ i, Q i * P i = algebraMap F (End F W) (c*b i))
    (hp' : ∀ i j, i ≠ j → P i * Q j + P j * Q i = 0)
    (hq' : ∀ i j, i ≠ j → Q i * P j + Q j * P i = 0)
    (x : Fin 14 → L) (hx : (∑ i, algebraMap F L (b i) * x i^2) = 0) (hu : U.FG) :
    let Y := imageLayer14 P Q x U
    ∀ᶠ n in atTop, dim (Y true (n+1)) - dim (Y false (n+1)) =
      dim (Y true n) - dim (Y false n) := by
  intro Y
  filter_upwards [imageLayer14_sum hb hc hp hq hp' hq' x hx hu,
    imageLayer14_sum hb hc hq hp hq' hp' x hx hu] with n hn hn'
  have e : dim (Y true (n+1)) + dim (Y false n) =
      dim (Y false (n+1)) + dim (Y true n) := hn.trans hn'.symm
  omega
end

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {b : Fin 14 → F}

def PairBalanceN14 (D : ℕ) (F L : Type) [Field F] [Field L] [Algebra F L] : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module F M] [Module L M]
    [IsScalarTower F L M] [FiniteDimensional L M]
    {B : (Fin 14 → F) →ₗ[F] (Fin 14 → F) →ₗ[F] F} {g : (Fin 14 → F) →ₗ[F] L}
    {C : (Fin 14 → F) → (Fin 14 → F) → Bool → End L M}
    {Y : Bool → ℕ → Submodule F M} {V : Submodule F L},
    V.FG → TailDeg D (growth V) → 13 ≤ finrank F (Fin 14 → F) →
    (∀ v w, B v w = B w v) → (∀ v, (∀ w, B v w = 0) → v = 0) →
    g.range = V → PairAction B g C Y →
    (∀ s i, Y s i = V^i • Y s 0) → (∀ s, (Y s 0).FG) →
    (∀ s, TailDeg D (fun n => dim (Y s n))) →
    (∀ᶠ n in atTop, dim (Y true (n+1)) - dim (Y false (n+1)) =
      dim (Y true n) - dim (Y false n)) →
    ∀ᶠ n in atTop, finrank F (Y true n) = finrank F (Y false n)

set_option maxHeartbeats 950000 in
theorem balanced_of_pairN14 {D : ℕ} [CharZero F] (hb : ∀ i, b i ≠ 0)
    (x : Fin 14 → L) (hx : (∑ i, algebraMap F L (b i) * x i ^ 2) = 0)
    (h : PairBalanceN14 D F L) : BalancedN14 D F L b x := by
  intro W _ _ _ c hc P Q hp hq hp' hq' V U hu hd
  by_cases hne : U = ⊥
  · subst U
    refine Eventually.of_forall fun m => ?_
    rw [Submodule.mul_bot,layer_bot,Submodule.map_bot,Submodule.map_bot]
  have hv : V.FG := Submodule.fg_span (Set.finite_range x)
  obtain ⟨B,g,C,hs,hn,he,hC⟩ := spin_action14 hb hc hp hq hp' hq' x U
  have hr : 13 ≤ finrank F (Fin 14 → F) := by simp
  exact h (M := L ⊗[F] W) (B := B) (g := g) (C := C) (Y := imageLayer14 P Q x U)
    hv (growth_of_section hv hu hne hd) hr hs hn he hC
    (imageLayer14_pow P Q x U) (imageLayer14_fg P Q x hu) (imageLayer14_growth P Q x hu hd)
    (imageLayer14_shift hb hc hp hq hp' hq' x hx hu)
end

end Kap15.Hilbert
