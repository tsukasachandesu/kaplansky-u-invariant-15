import QuadOverOdd
import PlaneSpecialize
import NoPlane

/-! Transporting an isotropic two-plane to an explicit degree-two step. -/
namespace Kap15
variable {F L M : Type} [Field F] [Field L] [Field M]
variable {n : ℕ}

theorem pair_map {x y : Fin n → L} (hli : LinearIndependent L ![x,y])
    (f : L →+* M) : LinearIndependent M ![f ∘ x,f ∘ y] := by
  obtain ⟨hne,hx⟩ := linearIndependent_fin2.mp hli
  have hy : y ≠ 0 := hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  change y i ≠ 0 at hi
  refine linearIndependent_fin2.mpr ⟨?_,?_⟩
  · intro h
    exact ((map_ne_zero f).mpr hi) (congrFun h i)
  · intro b hb
    change b • (f ∘ y) = f ∘ x at hb
    have he (j) : b * f (y j) = f (x j) := congrFun hb j
    have e : f (x i / y i) = b := by rw [map_div₀, ← he, mul_div_cancel_right₀ _ ((map_ne_zero f).mpr hi)]
    apply hx (x i / y i)
    change (x i / y i) • y = x
    funext j
    apply f.injective
    rw [Pi.smul_apply,smul_eq_mul,map_mul,e,he]

theorem HasTwoPlane.over_odd [CharZero F] {a : Fin 15 → F} (h : HasTwoPlane a) :
    ∃ (K M : Type) (_ : Field K) (_ : Field M) (_ : Algebra F K) (_ : Algebra K M)
      (_ : FiniteDimensional F K) (_ : FiniteDimensional K M),
      Odd (Module.finrank F K) ∧ Module.finrank K M = 2 ∧
      ¬ NoPlane (fun i => algebraMap K M (algebraMap F K (a i))) := by
  obtain ⟨L,_,_,_,hl,x,y,li,hx,hy,hxy⟩ := h
  obtain ⟨K,M,_,_,_,_,_,_,f,ho,hd,hf⟩ := quad_over_odd hl
  refine ⟨K,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,ho,hd,fun hn => hn _ _ (pair_map li f) ?_ ?_ ?_⟩
  · simpa only [map_sum,map_mul,map_pow,map_zero,hf,Function.comp_apply] using congrArg f hx
  · simpa only [map_sum,map_mul,map_pow,map_zero,hf,Function.comp_apply] using congrArg f hy
  · simpa only [map_sum,map_mul,map_zero,hf,Function.comp_apply] using congrArg f hxy

end Kap15
