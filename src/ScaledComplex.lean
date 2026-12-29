import ComplexData

/-!
# Amplifying the rank and image divisor of a complex

Two copies double both the rank and the image divisor. This keeps the
same Hilbert congruence while allowing us to use the fixed data type.
-/

namespace Kap15.Hilbert
open Module
open scoped Pointwise

structure ScaledComplex {F L : Type} [Field F] [Field L] [Algebra F L]
    (r k : ℕ) (V : Submodule F L) where
  M : Type
  [ac : AddCommGroup M]
  [fm : Module F M]
  [lm : Module L M]
  [tower : IsScalarTower F L M]
  [fin : FiniteDimensional L M]
  T : Submodule F L → Submodule F M
  d : M →ₗ[L] M
  fg : ∀ U, U.FG → (T U).FG
  rank : ∀ U, U.FG → Module.finrank F (T U) = r*k*Module.finrank F U
  action : ∀ U, T (V * U) = V • T U
  div : ∀ U, U.FG → r ∣ Module.finrank F ((T U).map (d.restrictScalars F))
  sub : ∀ U, (T U).map (d.restrictScalars F) ≤
    T (V * U) ⊓ LinearMap.ker (d.restrictScalars F)
  sup : ∀ U, V • (T U ⊓ LinearMap.ker (d.restrictScalars F)) ≤
    (T U).map (d.restrictScalars F)

variable {F L : Type} [Field F] [Field L] [Algebra F L]
    {M : Type} [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    {r k : ℕ} {V : Submodule F L}

theorem sq_dim (P : Submodule F M) (h : P.FG) :
    finrank F (P.prod P) = 2 * finrank F P := by
  let e : ↥(P.prod P) ≃ₗ[F] P × P :=
    { toFun := fun x => (⟨x.val.1,x.prop.1⟩,⟨x.val.2,x.prop.2⟩)
      invFun := fun x => ⟨(x.1.val,x.2.val),x.1.prop,x.2.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite F P := Module.Finite.iff_fg.mpr h
  rw [e.finrank_eq,Module.finrank_prod,two_mul]

theorem sq_action (V : Submodule F L) (P : Submodule F M) :
    (V • P).prod (V • P) = V • P.prod P := by
  refine le_antisymm ?_ ?_
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ∈ V • P at hx
    change y ∈ V • P at hy
    have h₁ : (x,(0:M)) ∈ V • P.prod P := by
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro a ha z hz
        simpa using (Submodule.smul_mem_smul ha
          (show (z,(0:M)) ∈ P.prod P from ⟨hz,zero_mem P⟩))
      · intro u v hu hv
        simpa using add_mem hu hv
    have h₂ : ((0:M),y) ∈ V • P.prod P := by
      refine Submodule.smul_induction_on hy ?_ ?_
      · intro a ha z hz
        simpa using (Submodule.smul_mem_smul ha
          (show ((0:M),z) ∈ P.prod P from ⟨zero_mem P,hz⟩))
      · intro u v hu hv
        simpa using add_mem hu hv
    simpa using add_mem h₁ h₂
  · refine Submodule.smul_le.mpr ?_
    intro a ha u hu
    exact ⟨Submodule.smul_mem_smul ha hu.1,Submodule.smul_mem_smul ha hu.2⟩

theorem double_scaled (h : ScaledComplex r k V) :
    Nonempty (ScaledComplex (2*r) k V) := by
  obtain ⟨M,T,d,fg,rank,action,div,sub,sup⟩ := h
  let D := d.prodMap d
  let f := d.restrictScalars F
  have eq : D.restrictScalars F = f.prodMap f := rfl
  refine ⟨{ M := M × M
            T := fun U => (T U).prod (T U)
            d := D
            fg := fun U hu => (fg U hu).prod (fg U hu)
            rank := ?_
            action := ?_
            div := ?_
            sub := ?_
            sup := ?_ }⟩
  · intro U hu
    rw [sq_dim (T U) (fg U hu),rank U hu]
    ring
  · intro U
    rw [action U,sq_action]
  · intro U hu
    rw [eq,LinearMap.prodMap_map_prod,sq_dim _ ((fg U hu).map f)]
    exact Nat.mul_dvd_mul_left 2 (div U hu)
  · intro U
    rw [eq,LinearMap.prodMap_map_prod,LinearMap.ker_prodMap,Submodule.prod_inf_prod]
    exact Submodule.prod_mono (sub U) (sub U)
  · intro U
    rw [eq,LinearMap.prodMap_map_prod,LinearMap.ker_prodMap,Submodule.prod_inf_prod,← sq_action]
    exact Submodule.prod_mono (sup U) (sup U)

theorem four_copies (h : ScaledComplex 4096 k V) :
    Nonempty (ComplexData k V) := by
  obtain ⟨h₁⟩ := double_scaled h
  obtain ⟨⟨M,T,d,fg,rank,action,div,sub,sup⟩⟩ := double_scaled h₁
  exact ⟨⟨M,T,d,fg,rank,action,div,sub,sup⟩⟩

end Kap15.Hilbert
