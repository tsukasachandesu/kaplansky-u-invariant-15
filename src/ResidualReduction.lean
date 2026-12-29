import PairVanishN

/-! A linear system only has to generate the quotient that remains. -/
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

def ReductionOn (V T : Submodule F L) (U : Submodule F M)
    (Z : ℕ → Submodule F M) : Prop :=
  ∀ᶠ n in atTop, V^(n+1) • U ≤ T • (V^n • U) ⊔ Z (n+1)

theorem ReductionOn.mono {Z' : ℕ → Submodule F M}
    (h : ReductionOn V T U Z) (hz : Z ≤ Z') : ReductionOn V T U Z' :=
  Filter.Eventually.mono h fun n hn => hn.trans (sup_le_sup le_rfl (hz _))

theorem ReductionOn.iter (h : ReductionOn V T U Z) (hle : T ≤ V)
    (hz : Coherent V Z) (r : ℕ) :
    ∀ᶠ n in atTop, V^(n+r) • U ≤ T^r • (V^n • U) ⊔ Z (n+r) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero,pow_zero,Submodule.one_smul]
    exact Eventually.of_forall fun _ => le_sup_left
  | succ r ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    filter_upwards [ih,eventually_ge_atTop N] with n hn hn'
    rw [← Nat.add_assoc]
    refine (hN (n+r) (by omega)).trans (sup_le ?_ le_sup_right)
    refine (Submodule.smul_mono (le_refl T) hn).trans ?_
    rw [Submodule.smul_sup,pow_succ',Graded.mul_action]
    exact sup_le_sup le_rfl ((Submodule.smul_mono hle le_rfl).trans (hz _))

namespace ResidualCut

def vanishes (U : Submodule F M) (Z : ℕ → Submodule F M) (r : ℕ) : Submodule F L where
  carrier := {a | ∀ y ∈ U, a • y ∈ Z r}
  zero_mem' y _ := by simp
  add_mem' := fun ha hb y hy => by rw [add_smul];exact add_mem (ha y hy) (hb y hy)
  smul_mem' := fun r _ ha y hy => by rw [smul_assoc];exact smul_mem _ r (ha y hy)

theorem reduce (h : ReductionOn V T U Z) (ht : T ≤ V)
    (hz : Coherent V Z) {r : ℕ} (hi : T^(r+1) ≤ V^r * J ⊔ vanishes U Z (r+1)) :
    ReductionOn V J U Z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.iter ht hz (r+1))
  refine eventually_atTop.mpr ⟨N+r,fun i hi' => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
  rw [Nat.add_assoc]
  apply (hN n (by omega)).trans
  refine sup_le ((Submodule.smul_mono hi le_rfl).trans ?_) le_sup_right
  rw [Submodule.sup_smul,← Graded.mul_action,← Graded.mul_action,pow_add V n r,
    ← Graded.mul_action,show V^r*J*V^n = J*(V^n*V^r) by ac_rfl]
  refine sup_le le_sup_left (le_trans ?_ le_sup_right)
  rw [mul_comm,Graded.mul_action,Nat.add_comm n (r+1)]
  apply le_trans _ (hz.pow (r+1) n)
  exact Submodule.smul_mono le_rfl (Submodule.smul_le.mpr fun _ ha y hy => ha y hy)

theorem span_power {x : L} (he : T = F ∙ x ⊔ J) (hle : T ≤ V) (r : ℕ) :
    T^(r+1) ≤ F ∙ (x^(r+1)) ⊔ V^r*J := by
  have hx : F ∙ x ≤ V := (show F ∙ x ≤ T by rw [he]; exact le_sup_left).trans hle
  have hv (n : ℕ) : T^n ≤ V^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ];exact mul_le_mul' ih hle
  induction r with
  | zero => simp [he]
  | succ r ih =>
    rw [pow_succ T (r+1)]
    nth_rw 2 [he]
    rw [Submodule.mul_sup]
    apply sup_le _ ((mul_le_mul' (hv (r+1)) le_rfl).trans le_sup_right)
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.sup_mul,Submodule.span_mul_span,Set.singleton_mul_singleton,← pow_succ,
      mul_right_comm (V^r) J (F ∙ x),pow_succ V r]
    exact sup_le_sup le_rfl (mul_le_mul' (mul_le_mul' le_rfl hx) le_rfl)

end ResidualCut

end Kap15.Hilbert
end
