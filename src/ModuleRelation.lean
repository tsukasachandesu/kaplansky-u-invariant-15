import PairVanishN
/-! Homogeneous relations on the residual quotient after Clifford cuts.
The bound on the order is imposed on the quotient only. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F L M R : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M]
    {V J T : Submodule F L} {U : Submodule F M} {Z : ℕ → Submodule F M}
    {D : ℕ} {f : Seq}

namespace ResidualCut
open CutN

theorem order_bound (hg : TailDeg D f) (c : ℕ) :
    ∃ k : ℕ, (c:ℤ) * f ((D+1)*k) < ((k:ℤ)+1)^D := by
  have h : Lead D (fun i => (c:ℤ) * f ((D+1)*i)) 0 := by
    simpa only [mul_zero] using! (((tail_iff.mp hg).scale (c:ℤ)).stride (Nat.succ_pos D))
  have hh := ((pow_lead D).shift_sum 1).sub h
  have he : 0 < (D.factorial : ℤ) - 0 := by rw [sub_zero];exact_mod_cast Nat.factorial_pos D
  obtain ⟨k,hk⟩ := (eventually_pos (hh.mono fun _ e => he.trans_eq e.symm)).exists
  refine ⟨k,?_⟩
  change 0 < ((↑(k+1) : ℤ)^D) - (c:ℤ)*f ((D+1)*k) at hk
  simpa only [Nat.cast_add,Nat.cast_one] using sub_pos.mp hk

set_option maxHeartbeats 810000 in
theorem relation (hv : V.FG) (hu : U.FG)
    (hle : ∀ i, Z i ≤ V^i • U) (hf : ∀ n, dim (V^n • U) - dim (Z n) ≤ f n)
    (hg : TailDeg D f) {u : Fin (D+1) → L} (hm : ∀ i, u i ∈ V) :
    ∃ (k : ℕ) (p : Grid D k → F),
      (∀ y ∈ U, (∑ i, p i • monomial u i) • y ∈ Z ((D+1)*k)) ∧ ¬∀ i, p i = 0 := by
  obtain ⟨k,hk⟩ := order_bound hg (finrank F U)
  let n := (D+1)*k
  let Y := V^n • U
  let Q := Y.map (Z n).mkQ
  have hy : Y.FG := finite_action (hv.pow n) hu
  have : FiniteDimensional F U := Module.Finite.of_fg hu
  have : FiniteDimensional F Q := Module.Finite.of_fg (hy.map _)
  let w (i : Grid D k) : U →ₗ[F] Q :=
    let g := (LinearMap.lsmul L M (monomial u i)).restrictScalars F
    (((Z n).mkQ.comp g).comp U.subtype).codRestrict Q (fun y =>
      ⟨_, Submodule.smul_mem_smul (mono_mem hm i) y.property,rfl⟩)
  have hdim : (finrank F Q : ℤ) ≤ f n := by
    have e := rank_nullity (Z n).mkQ Y hy
    rw [Submodule.ker_mkQ,inf_eq_right.mpr (hle n)] at e
    change dim (Y.map (Z n).mkQ) ≤ f n
    rw [eq_sub_of_add_eq e]
    exact hf n
  have hn : ¬LinearIndependent F w := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [Module.finrank_linearMap] at hh
    simp only [Grid,Fintype.card_fun,Fintype.card_fin] at hh
    have ht : ((k:ℤ)+1)^D ≤ (finrank F U:ℤ)* (finrank F Q:ℤ) := by exact_mod_cast hh
    exact not_le.mpr hk (ht.trans (mul_le_mul_of_nonneg_left hdim (by positivity)))
  have hn' := mt (Fintype.linearIndependent_iff (R := F) (v := w)).mpr hn
  obtain ⟨p,hp⟩ := not_forall.mp hn'
  obtain ⟨he,h₀⟩ := Classical.not_imp.mp hp
  refine ⟨k,p,?_,h₀⟩
  intro y hy'
  let z : U := ⟨y,hy'⟩
  have hw : ∀ i, Q.subtype (w i z) = (Z n).mkQ (monomial u i • y) := fun _ => rfl
  have hl := congrArg Q.subtype (DFunLike.congr_fun he z)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,
    map_sum,map_smul,hw,map_zero] at hl
  change _ ∈ Z n
  apply (Submodule.Quotient.mk_eq_zero (Z n)).mp
  change (Z n).mkQ _ = 0
  simpa only [Finset.sum_smul,smul_assoc,map_sum,map_smul] using hl

end ResidualCut

end Kap15.Hilbert
end
