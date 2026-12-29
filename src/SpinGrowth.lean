import PairAction
import PowerGrowth

/-! Passing a bound on the section growth to the two image sequences. -/

namespace Kap15.Hilbert
open Module Kap15.Hilbert.Graded Filter
open scoped Pointwise TensorProduct
variable {F L W : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup W] [Module F W] {V U : Submodule F L} {d : ℕ}

theorem growth_of_section (hv : V.FG) (hu : U.FG) (hne : U ≠ ⊥)
    (h : TailDeg d (sectionDim V U)) : TailDeg d (growth V) := by
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine tail_iff.mpr (Lead.of_zero_bound (polynomial_growth hv) _ (tail_iff.mp h)
    (fun _ => Int.natCast_nonneg _) (Eventually.of_forall ?_))
  intro n
  change dim (V^n) ≤ dim (V^n * U)
  rw [← dim_mul hx' (V^n),mul_comm]
  exact dim_le (Submodule.smul_mono le_rfl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
    ((hv.pow n).mul hu)

variable (P Q : Fin 16 → End F W) (x : Fin 16 → L)

theorem imageLayer_pow (U : Submodule F L) (s : Bool) (n : ℕ) :
    imageLayer P Q x U s n =
      (Submodule.span F (Set.range x))^n • imageLayer P Q x U s 0 := by
  unfold imageLayer
  rw [layer_action,map_action,pow_zero,one_mul]

variable [FiniteDimensional F W]

theorem imageLayer_fg (hu : U.FG) (s : Bool) : (imageLayer P Q x U s 0).FG := by
  unfold imageLayer
  rw [pow_zero,one_mul]
  exact (layer_fg W U hu).map _

theorem imageLayer_growth (hu : U.FG)
    (h : TailDeg d (sectionDim (Submodule.span F (Set.range x)) U)) (s : Bool) :
    TailDeg d (fun n => dim (imageLayer P Q x U s n)) := by
  let V := Submodule.span F (Set.range x)
  have hv : V.FG := Submodule.fg_span (Set.finite_range x)
  have hp : PolyTail (fun n => dim (imageLayer P Q x U s n)) := by
    have e : (fun n => dim (imageLayer P Q x U s n)) =
        (fun n : ℕ => dim (V^n • imageLayer P Q x U s 0)) :=
      funext fun n => congrArg dim (imageLayer_pow P Q x U s n)
    rw [e]
    exact Graded.power_degrees hv (imageLayer_fg P Q x hu s)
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

end Kap15.Hilbert
