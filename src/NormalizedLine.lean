import LineReflection

/-!
# Normalize the last coordinate of the generic point of a line
-/

namespace Kap15.Hilbert
open scoped Pointwise
open Module Submodule

theorem normalized_line (F : Type) [Field F] [CharZero F] {K L : Type} [Field K] [Field L]
    [Algebra F K] [Algebra K L] [FiniteDimensional K L] [Algebra F L] [IsScalarTower F K L]
    {a : Fin 15 → F} {x y : Fin 15 → L} (ha : Aniso a) (hli : LinearIndependent L ![x,y])
    (hx : (∑ i, algebraMap K L (algebraMap F K (a i)) * x i ^ 2) = 0)
    (hy : (∑ i, algebraMap K L (algebraMap F K (a i)) * y i ^ 2) = 0)
    (hxy : (∑ i, algebraMap K L (algebraMap F K (a i)) * x i * y i) = 0) :
    ∃ (z : Fin 15 → RatFunc L) (U : Submodule F (RatFunc L)),
      U.FG ∧ 1 ≤ U ∧ z (Fin.last 14) = 1 ∧
      (∑ i, algebraMap F (RatFunc L) (a i) * z i ^ 2) = 0 ∧
      ∀ n : ℕ, finrank K
        ((span K (Set.range z)) ^ n * extend K U : Submodule K (RatFunc L)) =
        finrank K L * (n+1) := by
  let b := fun i => algebraMap F K (a i)
  obtain ⟨w,U,hu,h1,hq,hg⟩ := plane_line F (K := K) (a := b) hli hx hy hxy
  have hn : w ≠ 0 := by
    intro hw
    have e : span K (Set.range w) = ⊥ := by
      rw [hw]
      apply eq_bot_iff.mpr
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact zero_mem _
    have h := hg 1
    rw [e,pow_one,Submodule.bot_mul,finrank_bot] at h
    have : 0 < finrank K L := Module.finrank_pos
    omega
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hc (i) : b i ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F K).injective).mpr (anisotropic_coeff_ne_zero a ha i)
  have hs (i j) (hij : i ≠ j) : b i + b j ≠ 0 := by
    unfold b
    rw [←map_add]
    exact (map_ne_zero_iff _ (algebraMap F K).injective).mpr (pair_sum_ne ha i j hij)
  obtain ⟨v,hv,hv0,he⟩ := reflect_span hc hs hq hn (Fin.last 14)
  let u := (v (Fin.last 14))⁻¹
  refine ⟨fun i => u * v i,U,hu,h1,inv_mul_cancel₀ hv,?_,?_⟩
  · simp only [IsScalarTower.algebraMap_apply F K (RatFunc L)]
    change Subform.Q (fun i => algebraMap K (RatFunc L) (b i)) (fun i => u * v i) = 0
    rw [Subform.Qmul,show Subform.Q (fun i => algebraMap K (RatFunc L) (b i)) v = 0 from hv0,
      mul_zero]
  · intro n
    rw [line_scale_rank (inv_ne_zero hv),he,hg]

end Kap15.Hilbert

#print axioms Kap15.Hilbert.normalized_line
