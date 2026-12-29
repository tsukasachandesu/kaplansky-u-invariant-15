import TailComplex
import ScaledComplex

/-! Folding a two-periodic complex. Only the sum of the two image
dimensions has to satisfy the stronger divisibility condition. -/

namespace Kap15.Hilbert
open Module Filter
open scoped Pointwise

variable {F L M : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]

theorem pair_dim (P Q : Submodule F M) (hp : P.FG) (hq : Q.FG) :
    finrank F (P.prod Q) = finrank F P + finrank F Q := by
  let e : ↥(P.prod Q) ≃ₗ[F] P × Q :=
    { toFun := fun x => (⟨x.val.1,x.prop.1⟩,⟨x.val.2,x.prop.2⟩)
      invFun := fun x => ⟨(x.1.val,x.2.val),x.1.prop,x.2.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite F P := Module.Finite.iff_fg.mpr hp
  have : Module.Finite F Q := Module.Finite.iff_fg.mpr hq
  rw [e.finrank_eq,Module.finrank_prod]

section Maps

def offDiag (p q : End L M) : End L (M × M) :=
  (p.comp (LinearMap.snd L M M)).prod (q.comp (LinearMap.fst L M M))

theorem offDiag_image (p q : End L M) (U : Submodule F M) :
    (U.prod U).map ((offDiag p q).restrictScalars F) =
      (U.map (p.restrictScalars F)).prod (U.map (q.restrictScalars F)) := by
  apply le_antisymm
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,⟨x,hx,rfl⟩⟩
  · rintro ⟨x,y⟩ ⟨⟨u,hu,hux⟩,⟨v,hv,hvy⟩⟩
    exact ⟨(v,u),⟨hv,hu⟩,Prod.ext hux hvy⟩

theorem offDiag_kernel (p q : End L M) :
    LinearMap.ker ((offDiag p q).restrictScalars F) =
      (LinearMap.ker (q.restrictScalars F)).prod (LinearMap.ker (p.restrictScalars F)) := by
  apply le_antisymm
  · intro z hz
    change (p z.2,q z.1) = 0 at hz
    exact ⟨congrArg Prod.snd hz,congrArg Prod.fst hz⟩
  · intro z hz
    exact Prod.ext hz.2 hz.1

end Maps

set_option maxHeartbeats 750000 in
theorem fold_tail [FiniteDimensional L M]
    {V : Submodule F L} (T : Submodule F L → Submodule F M) (p q : End L M)
    (fg : ∀ U, U.FG → (T U).FG)
    (rank : ∀ U, U.FG → finrank F (T U) = 16384 * finrank F U)
    (action : ∀ U, T (V * U) = V • T U)
    (div : ∀ U, U.FG → TailDeg 3 (sectionDim V U) →
      ∀ᶠ m in atTop, 16384 ∣ finrank F ((T (V^m*U)).map (p.restrictScalars F)) +
        finrank F ((T (V^m*U)).map (q.restrictScalars F)))
    (subp : ∀ U, (T U).map (p.restrictScalars F) ≤ T (V*U) ⊓ LinearMap.ker (q.restrictScalars F))
    (subq : ∀ U, (T U).map (q.restrictScalars F) ≤ T (V*U) ⊓ LinearMap.ker (p.restrictScalars F))
    (supp : ∀ U, V • (T U ⊓ LinearMap.ker (q.restrictScalars F)) ≤ (T U).map (p.restrictScalars F))
    (supq : ∀ U, V • (T U ⊓ LinearMap.ker (p.restrictScalars F)) ≤ (T U).map (q.restrictScalars F))
    (hv : V.FG) : Nonempty (TailComplex 2 V) := by
  refine ⟨{ M := M × M
            T := fun U => (T U).prod (T U)
            d := offDiag p q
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
  · intro U hu hdeg
    filter_upwards [div U hu hdeg] with m hm
    have hfg := fg (V^m*U) ((hv.pow m).mul hu)
    rw [offDiag_image,pair_dim _ _ (hfg.map _) (hfg.map _)]
    exact hm
  · intro U
    rw [offDiag_image,offDiag_kernel,Submodule.prod_inf_prod]
    exact Submodule.prod_mono (subp U) (subq U)
  · intro U
    rw [offDiag_image,offDiag_kernel,Submodule.prod_inf_prod]
    apply Submodule.smul_le.mpr
    intro r hr z hz
    exact ⟨supp U (Submodule.smul_mem_smul hr hz.1),supq U (Submodule.smul_mem_smul hr hz.2)⟩

end Kap15.Hilbert
