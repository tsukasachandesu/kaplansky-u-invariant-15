import CurveGeneric
import CurvePowers

/-!
# Covering the section by a single chart

Clearing denominators of the inverse of g/s modulo h/s proves that
some power of s is a combination of h and g in the homogeneous ring.
-/

namespace Kap15.Curve
open Module
variable {E L : Type} [Field E] [Field L] [Algebra E L] {V : Submodule E L} {r N : ℕ}

theorem Axis.unit_power (s g : Axis V) (h : V)
    (hu : IsUnit (s.proj h (s.linear ⟨g.val,g.mem⟩))) :
    ∃ n : ℕ, s.val^(n+1) ∈ V^n * pairSpan E h.val g.val := by
  obtain ⟨u,hu'⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨z,rfl⟩ := s.proj_surj h u
  have he : s.proj h (1-s.linear ⟨g.val,g.mem⟩ * z) = 0 := by
    rw [map_sub,map_one,map_mul,hu',sub_self]
  obtain ⟨w,hw⟩ := (s.proj_zero h _).mp he
  have ee := congrArg (fun a : s.chart => a.val) hw
  change 1-g.val / s.val * z.val = h.val / s.val * w.val at ee
  field_simp [s.nz] at ee
  obtain ⟨n,hn⟩ := w.property
  obtain ⟨k,hk⟩ := z.property
  refine ⟨n+k,pair_mem.mpr ⟨w.val*s.val^(n+k),z.val*s.val^(n+k),?_,?_,?_⟩⟩
  · rw [pow_add s.val,←mul_assoc]
    exact pow_product hn (V.pow_mem_pow s.mem k)
  · rw [Nat.add_comm n k,pow_add s.val,←mul_assoc]
    exact pow_product hk (V.pow_mem_pow s.mem n)
  · rw [pow_succ]
    linear_combination -s.val^(n+k) * ee

theorem cover_axis [Infinite E] (hV : V.FG) (h : V) (hh : h.val ≠ 0)
    (hg : Growth V r N) :
    ∃ (g : Axis V) (M : ℕ), ∀ m ≥ M, V^(m+1) ≤ V^m * pairSpan E h.val g.val := by
  classical
  obtain ⟨t,ht⟩ := hV
  have hs : (t : Set L) ⊆ V := Submodule.span_le.mp ht.le
  let s (i : t) : Axis V :=
    if hi : i.val = 0 then ⟨h.val,h.property,hh⟩ else ⟨i.val,hs i.property,hi⟩
  obtain ⟨g,hg'⟩ := generic_axis ⟨t,ht⟩ h hh hg s
  have hc : ∀ x ∈ t, ∃ n : ℕ, x^(n+1) ∈ V^n * pairSpan E h.val g.val := by
    intro x hx
    by_cases h0 : x = 0
    · exact ⟨0,by simp [h0]⟩
    simpa only [s,h0,↓reduceDIte] using
      (s ⟨x,hx⟩).unit_power g h (hg' ⟨x,hx⟩)
  obtain ⟨n,hn⟩ := cover_generators hs hc
  rw [ht] at hn
  exact ⟨g,n,grow_powers hn le_rfl⟩

end Kap15.Curve
