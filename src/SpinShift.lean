import SpinAction

/-! In the polynomial range, the dimension difference of the two
images is constant. The kernel of either map is the preceding image
of the other after the filtration has stabilized. -/

namespace Kap15.Hilbert
open Module Kap15.Hilbert.Graded Filter
open scoped Pointwise TensorProduct
variable {F L W : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {b : Fin 16 → F} {c : F} {P Q : Fin 16 → End F W} {U : Submodule F L}

theorem imageLayer_sum [NeZero (2 : F)] (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0)
    (hp : ∀ i, P i * Q i = algebraMap F (End F W) (c*b i))
    (hq : ∀ i, Q i * P i = algebraMap F (End F W) (c*b i))
    (hp' : ∀ i j, i ≠ j → P i * Q j + P j * Q i = 0)
    (hq' : ∀ i j, i ≠ j → Q i * P j + Q j * P i = 0)
    (x : Fin 16 → L) (hx : (∑ i, algebraMap F L (b i) * x i^2) = 0) (hu : U.FG) :
    ∀ᶠ n in atTop, dim (imageLayer P Q x U true (n+1)) + dim (imageLayer P Q x U false n) =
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

theorem imageLayer_shift [NeZero (2 : F)] (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0)
    (hp : ∀ i, P i * Q i = algebraMap F (End F W) (c*b i))
    (hq : ∀ i, Q i * P i = algebraMap F (End F W) (c*b i))
    (hp' : ∀ i j, i ≠ j → P i * Q j + P j * Q i = 0)
    (hq' : ∀ i j, i ≠ j → Q i * P j + Q j * P i = 0)
    (x : Fin 16 → L) (hx : (∑ i, algebraMap F L (b i) * x i^2) = 0) (hu : U.FG) :
    let Y := imageLayer P Q x U
    ∀ᶠ n in atTop, dim (Y true (n+1)) - dim (Y false (n+1)) =
      dim (Y true n) - dim (Y false n) := by
  intro Y
  filter_upwards [imageLayer_sum hb hc hp hq hp' hq' x hx hu,
    imageLayer_sum hb hc hq hp hq' hp' x hx hu] with n hn hn'
  have e : dim (Y true (n+1)) + dim (Y false n) =
      dim (Y false (n+1)) + dim (Y true n) := hn.trans hn'.symm
  omega

end Kap15.Hilbert
