import CurveCover
import CurveRegular
import FiniteParity

/-!
# The Hilbert slope equals the dimension of an affine section ring

A single suitable chart computes the dimension, including nilpotents.
The section can be any nonzero element of the linear system.
-/

namespace Kap15.Curve
open Module
variable {E L : Type} [Field E] [Field L] [Algebra E L] {V : Submodule E L} {r N M : ℕ}

theorem Axis.ker_eq (g : Axis V) (h : V) (hV : V.FG) (hh : h.val ≠ 0)
    (hg : Growth V r N) (hc : ∀ m ≥ M, V^(m+1) ≤ V^m * pairSpan E h.val g.val)
    (n : ℕ) (hn : N ≤ n) (hm : M ≤ n) :
    LinearMap.ker (g.stage h (n+1)) = LinearMap.range (shift h n) := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker,stage_val,proj_zero] at hx
    obtain ⟨z,hz⟩ := hx
    obtain ⟨k,w,rfl⟩ := g.lift_total z
    have he := congrArg (fun a : g.chart => a.val) hz
    change x.val / g.val^(n+1) = h.val / g.val * (w.val / g.val^k) at he
    rw [div_mul_div_comm,div_eq_div_iff (pow_ne_zero _ g.nz)
      (mul_ne_zero g.nz (pow_ne_zero _ g.nz)),pow_succ' g.val] at he
    have he' : x.val * g.val^k = (g.val^n * w.val) * h.val := by
      apply mul_left_cancel₀ g.nz
      linear_combination he
    obtain ⟨u,hu,eu⟩ := descent h ⟨g.val,g.mem⟩ hV hh hg hc n hn hm x.property k
      (pow_product (V.pow_mem_pow g.mem n) w.property) he'
    exact ⟨⟨u,hu⟩,Subtype.ext eu⟩
  · rintro _ ⟨x,rfl⟩
    exact g.stage_zero h n x

theorem slope_eq [Infinite E] (hV : V.FG) (h : V) (hh : h.val ≠ 0)
    (hg : Growth V r N) : ∃ g : Axis V, finrank E (g.Cut h) = r := by
  obtain ⟨g,M,hc⟩ := cover_axis hV h hh hg
  have hmax : Growth V r (max N M) := fun n hn => hg n ((le_max_left _ _).trans hn)
  obtain ⟨m,hm,hs⟩ := g.full_stage h hV hh hmax
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have : ∀ k : ℕ, FiniteDimensional E (V^k : Submodule E L) := powers_finite hV
  have eq := (g.stage h (n+1)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,g.ker_eq h hV hh hg hc n (by omega) (by omega),
    LinearMap.finrank_range_of_inj (shift_injective hh n),hg n (by omega)] at eq
  exact ⟨g,by omega⟩

theorem even_of_slice [Infinite E] (hV : V.FG) (h : V) (hh : h.val ≠ 0)
    (hg : Growth V r N)
    (hcut : ∀ (g : Axis V) (K : Type) [Field K] [Algebra E K] [FiniteDimensional E K],
      (g.Cut h →ₐ[E] K) → 2 ∣ finrank E K) : 2 ∣ r := by
  obtain ⟨g,he⟩ := slope_eq hV h hh hg
  have := g.finite_cut h hV hh hg
  rw [←he]
  exact algebra_parity (hcut g)

end Kap15.Curve
