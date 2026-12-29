import CountPath
import MinimalFirst
import GrowthPlane

/-!
# A first defect in the divisibility of degrees of lines needs at least six charts.
-/

namespace Kap15
open Hilbert
variable {F K : Type} [Field F] [Field K] {m : ℕ} {a : Fin 15 → F}
    {p : F →+* K} {b : Fin 16 → K}

theorem Hilbert.GrowthParity.plane_four (h : GrowthParity 1 a) : PlaneDiv 4 a := by
  intro L _ _ _ x y hi hx hy hxy
  apply h.plane_degree ![x,y] hi
  intro r s
  fin_cases r <;> fin_cases s
  · simp only [←mul_assoc,sq] at hx
    exact hx
  · exact hxy
  · convert hxy using 1
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  · simp only [←mul_assoc,sq] at hy
    exact hy

theorem BadDepth.six (h : BadDepth m) : 6 ≤ m := by
  obtain ⟨F,_,_,a,K,_,p,ha,hd,path,hbad⟩ := h
  by_contra hn
  exact hbad (path.six ha hd (by omega : 1+m ≤ 6)).plane_four

theorem MinimalPlane.five [CharZero F] (h : MinimalPlane m a p b) : 5 ≤ m := by
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) p.injective
  have := notSquare h.aniso
  have : Fact (∀ t : ChartFrac K 13, t^2 ≠ radicand (m := 13) b + 0*t) :=
    inferInstanceAs (Fact (∀ t : Rat14 K, t^2 ≠ rad b + 0*t))
  have step : ChartPath K (Quad b) (algebraMap K (Quad b)) [16] :=
    .cons (m := 13) b (anisotropic_coeff_ne_zero b h.aniso) (.nil _)
  have bad : BadDepth (m+1) := ⟨F,inferInstance,inferInstance,a,Quad b,inferInstance,
    (algebraMap K (Quad b)).comp p,h.start,h.division,by
      rw [List.replicate_add];exact h.path.trans step,h.bad_last⟩
  have := bad.six
  omega

theorem ChartPath.length_of_loss [CharZero F] (path : ChartPath F K p (List.replicate m 16))
    (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (EvenAlg a))
    (h : ¬ Aniso (fun i => p (a i))) : 7 ≤ m := by
  by_contra hn
  exact h (path.aniso_six ha hd (by omega))

end Kap15
#print axioms Kap15.BadDepth.six
#print axioms Kap15.MinimalPlane.five
#print axioms Kap15.ChartPath.length_of_loss
