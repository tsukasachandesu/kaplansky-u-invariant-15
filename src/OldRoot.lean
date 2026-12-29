import FormerRoot
import OddBaseChange
import PlaneBound

/-! No plane after an old square root and an arbitrary later odd extension. -/

namespace Kap15
open Module
variable {F L U : Type} [Field F] [Field L] [Field U] [NeZero (2 : F)]
    {a : Fin 15 → F} {p : F →+* L} {ds : List ℕ}

theorem ChartPath.old_root_odd (path : ChartPath F L p ds)
    (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (EvenAlg a))
    (hlen : ds.foldl nextExponent 6 = 6)
    [Algebra L U] [FiniteDimensional L U] (ho : Odd (finrank L U)) (c : F) :
    ∃ (K : Type) (_ : Field K) (f : U →+* K) (t : K),
      t^2 = f (algebraMap L U (p c)) ∧
        NoPlane (fun i => f (algebraMap L U (p (a i)))) := by
  obtain ⟨T,_,j,z,hz,hn⟩ := path.former_root ha hd hlen c
  have : NeZero (2 : T) := NeZero.nat_of_injective (n := 2) (j.comp p).injective
  obtain ⟨K,_,_,_,f,hf,hc⟩ := odd_over_map j ho
  refine ⟨K,inferInstance,f,algebraMap T K z,by rw [← map_pow,hz,hc],?_⟩
  simp only [hc]
  exact NoPlane.odd_extension (n := 12) hn
    (fun i => (map_ne_zero j).mpr ((map_ne_zero p).mpr (ha i))) hf

omit [NeZero (2 : F)] in
theorem Reached.charts_six {f : K₀ →+* F} (h : Reached F f) :
    ∃ ds, ChartPath K₀ F f ds ∧ ds.foldl nextExponent 6 = 6 := by
  induction h with
  | base => exact ⟨[],.nil _,rfl⟩
  | @extend G _ g prior b hb hn ih =>
    obtain ⟨ds,hp,he⟩ := ih
    have : Fact (∀ r : ChartFrac G 13, r^2 ≠ radicand (m := 13) b + 0*r) := hn
    have step : ChartPath G (Quad b) (algebraMap G (Quad b)) [16] :=
      ChartPath.cons (m := 13) b (anisotropic_coeff_ne_zero b hb) (.nil _)
    refine ⟨ds ++ [16],hp.trans step,?_⟩
    rw [List.foldl_append,he]
    rfl

end Kap15
