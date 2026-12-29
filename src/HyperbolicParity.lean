import ConeParity
import SplitCoordinates
import SpinGrowth

/-! Splitting off a hyperbolic plane trades one degree of growth for
one factor of two. The vertex shift uses only the residual coordinates. -/
namespace Kap15.Hilbert
open Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F : Type} [Field F] [CharZero F] {a : Fin 15 → F} {c : Fin 13 → F} {k : ℕ}

theorem SplitsOne_weak (h : SplitsOne (n := 12) a c) (_hc : ∀ i, c i ≠ 0)
    (hG : GrowthParity k c) (hk : k ≤ 3) : WeakParity (k+1) a := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  intro T _ _ z hne hz U hu hd
  by_cases h0 : U = ⊥
  · subst U
    have he : sectionDim (space F z) (⊥ : Submodule F T) = 0 := by
      funext i
      unfold sectionDim dim
      rw [Submodule.mul_bot,finrank_bot]
      rfl
    rw [he]
    exact Eventually.of_forall fun i => by
      change (2 : ℤ) ^ (k+1) ∣ tau (k+1) 0
      rw [map_zero]
      exact dvd_zero _
  have hv : space F z ≠ ⊥ := by
    intro he
    apply hne
    funext i
    have hi := space_mem (F := F) z i
    rw [he] at hi
    exact hi
  obtain ⟨w,u,v,hq,hs⟩ := Cone.split_coordinates h z hz
  have hg := growth_of_section (space_fg z) hu h0 hd
  obtain ⟨r,x,y,N,hx0,hx,hy,hr,he,hrd⟩ :=
    Cone.vertex c (space_fg z) hv (hg.mono (by omega)) hq hs
  exact Cone.weak_of_slice hG (space_fg z) hu hx0 hx hy hr he hrd hd

#print axioms SplitsOne_weak
end Kap15.Hilbert
