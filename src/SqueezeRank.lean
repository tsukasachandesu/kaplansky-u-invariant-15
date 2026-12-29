import ExpansionRank
import FilteredDenominator

/-!
# Squeezing the dimensions of product spaces over a filtered field

The shift k is uniform in n. The same basis supplies the upper and
lower bounds even when the original finite space has E-linear relations.
-/

namespace Kap15.Hilbert
open scoped Pointwise
open Module Submodule
variable {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]

private theorem finite_action_field {A : Submodule F E} {S : Submodule F L}
    (ha : A.FG) (hs : S.FG) : FiniteDimensional F (A • S : Submodule F L) := by
  rw [←map_mul_eq_action]
  exact Module.Finite.of_fg ((ha.map _).mul hs)

private theorem shift_bound {W : Submodule F E} (hw : W.FG)
    {S U : Submodule F L} (hs : S.FG) {k : ℕ} {d : E} (hd : d ≠ 0)
    (he : ∀ x ∈ U, d • x ∈ W^k • S) (n : ℕ) :
    finrank F (W^n • U : Submodule F L) ≤ finrank F (W^(k+n) • S : Submodule F L) := by
  let f := LinearMap.mul F L (algebraMap E L d)
  have hi : Function.Injective f := fun _ _ eq =>
    mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap E L).injective).mpr hd) eq
  have hle : (W^n • U : Submodule F L).map f ≤ W^(k+n) • S := by
    rintro _ ⟨z,hz,rfl⟩
    refine Submodule.smul_induction_on (p := fun w => f w ∈ W^(k+n) • S) hz ?_ ?_
    · intro a ha x hx
      change algebraMap E L d * (a • x) ∈ _
      rw [←Algebra.smul_def,smul_comm,Nat.add_comm]
      exact coefficient_step ha (he x hx)
    · intro x y hx hy;rw [map_add];exact Submodule.add_mem _ hx hy
  have := finite_action_field (hw.pow (k+n)) hs
  rw [((W^n • U : Submodule F L).equivMapOfInjective f hi).finrank_eq]
  exact Submodule.finrank_mono hle

theorem squeeze_rank {W : Submodule F E} (hw : W.FG) (h1 : 1 ≤ W)
    (hfrac : ∀ a : E, ∃ (n : ℕ) (u v : E), u ∈ W^n ∧ v ∈ W^n ∧ v ≠ 0 ∧ a * v = u)
    (U : Submodule F L) (hu : U.FG) :
    let r := finrank E (span E (U : Set L))
    let V := W.map (IsScalarTower.toAlgHom F E L).toLinearMap
    ∃ k : ℕ, ∀ n : ℕ, r * finrank F (W^n : Submodule F E) ≤ finrank F (V^n * U : Submodule F L) ∧
      finrank F (V^n * U : Submodule F L) ≤ r * finrank F (W^(k+n) : Submodule F E) := by
  have hfin : FiniteDimensional E (span E (U : Set L)) := Module.Finite.of_fg hu.span
  obtain ⟨v,hv,he,hli⟩ := exists_fun_fin_finrank_span_eq E (U : Set L)
  let S := span F (Set.range v)
  have hs : S.FG := fg_span (Set.finite_range _)
  have hsU : S ≤ U := span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hv i)
  have hU : (U : Set L) ⊆ span E (S : Set L) := by
    rw [show S = span F (Set.range v) by rfl,span_span_of_tower,he]
    exact subset_span
  obtain ⟨k,d,_,hd,he'⟩ := clear_many h1 hfrac U hu hU
  dsimp only
  refine ⟨k,?_⟩
  intro n
  rw [←Submodule.map_pow,map_mul_eq_action,
    ←rank_expansion v (W^n) hli (hw.pow n),←rank_expansion v (W^(k+n)) hli (hw.pow _)]
  have := finite_action_field (hw.pow n) hu
  exact ⟨Submodule.finrank_mono (Submodule.smul_mono le_rfl hsU),shift_bound hw hs hd he' n⟩

end Kap15.Hilbert
