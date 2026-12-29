import DiagTau
import ActionPolynomial

/-! The rank formula for one differential, uniform on a diagonal. -/
noncomputable section
namespace Kap15.Hilbert
open Filter Kap15.Hilbert.Graded
open scoped Pointwise

variable {F L M : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M] {V W : Submodule F L} {U : Submodule F M} {d : ℕ}
    {f : M →ₗ[L] M}

def Contracting (V : Submodule F L) (f : M →ₗ[L] M) (U : Submodule F M) : Prop :=
  ∀ Z : Submodule F L, (Z • U).map (f.restrictScalars F) ≤
    (V • Z • U) ⊓ LinearMap.ker (f.restrictScalars F) ∧
    V • ((Z • U) ⊓ LinearMap.ker (f.restrictScalars F)) ≤
      (Z • U).map (f.restrictScalars F)

theorem Contracting.stretch (h : Contracting V f U) (W : Submodule F L) :
    Contracting V f (W • U) := by
  intro Z
  simpa only [mul_action] using h (Z*W)

theorem Contracting.value_rank (h : Contracting V f U)
    (hv : V.FG) (hd : TailDeg (d+1) (growth V)) (hu : U.FG) :
    ∀ᶠ i in atTop, value d (fun m => dim (V^m • U)) (i+1) =
      2^(d+1)*dim (V^i • U.map (f.restrictScalars F)) := by
  let g := f.restrictScalars F
  let r (i : ℕ) := dim (V^i • U.map g)
  have hr : TailDeg (d+1) r := action_degree hv hd (hu.map g)
  obtain ⟨l,hl⟩ := shift_kernel V hv hu f
  have he : ∀ i ≥ l, dim (V^(i+1) • U) = r i + r (i+1) := by
    intro i hi
    have e : (V^(i+1) • U) ⊓ LinearMap.ker g = (V^i • U).map g := by
      refine le_antisymm ?_ ?_
      · rw [hl i hi]
        exact (h _).2
      rw [pow_succ',mul_action]
      exact (h _).1
    rw [←rank_nullity g _ (finite_action (hv.pow _) hu),e]
    unfold r g
    rw [map_action,map_action,add_comm]
  filter_upwards [tail_iff.mp hr,eventually_ge_atTop l] with i hi hi'
  have hv' : delta (d+1) (fun j => r (i+j)) 0 = 0 := by
    simpa only [delta_shift,Nat.add_zero] using hi
  have he' (j : ℕ) : (1:ℤ) * dim (V^(i+1+j) • U) = r (i+j) + r (i+(j+1)) := by
    rw [one_mul,show i+1+j=i+j+1 by omega,←Nat.add_assoc i j 1]
    exact he (i+j) (by omega)
  have key := tau_of_exact d 1 (fun j => dim (V^(i+1+j) • U)) (fun j => r (i+j)) he' hv'
  rw [one_mul,Nat.add_zero] at key
  exact key

theorem Contracting.diagonal (h : Contracting V f U)
    (hv : V.FG) (hd : TailDeg (d+1) (growth V)) (hw : W.FG) (hu : U.FG) :
    ∀ᶠ n in atTop, tau d (fun i => dim (V^(n+1+i) • W^n • U)) =
      2^(d+1)*dim (V^n • W^n • U.map (f.restrictScalars F)) := by
  obtain ⟨_,hp⟩ := uniform_exists hv hw hu
  obtain ⟨_,hq⟩ := uniform_exists hv hw (hu.map (f.restrictScalars F))
  apply ((hp.of_value d).translate 1).on_diag (hq.scale (2^(d+1)))
  intro j
  have e := (h.stretch (W^j)).value_rank hv hd (finite_action (hw.pow j) hu)
  simpa only [map_action,table,Graded.layer] using e

#print axioms Contracting.diagonal
end Kap15.Hilbert
end
