import H4EulerSpreadGroup

/-! # 同じ基礎体上の開部分への全射と連続する制限 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open Low

theorem open_comp (f : T ⟶ V) (g : V ⟶ P) [IsPreimmersion f] [IsPreimmersion g]
    [Flat f] [Flat g] (m : ℤ) :
    openChow (f ≫ₘ g) m = (openChow f m).comp (openChow g m) := by
  apply ext_prime
  intro x
  rw [AddMonoidHom.comp_apply]
  by_cases hx : x ∈ Set.range g
  · obtain ⟨v,rfl⟩ := hx
    rw [openChow_prime]
    by_cases hv : v ∈ Set.range f
    · obtain ⟨t,rfl⟩ := hv
      exact (openChow_prime (f ≫ₘ g) m t).trans (openChow_prime f m t).symm
    · have h : g v ∉ Set.range (f ≫ₘ g) := by
        rintro ⟨t,ht⟩
        exact hv ⟨t,g.injective ht⟩
      rw [openChow_boundary _ _ h,openChow_boundary _ _ hv]
  · have h : x ∉ Set.range (f ≫ₘ g) := by
      rintro ⟨t,ht⟩
      exact hx ⟨f t,ht⟩
    rw [openChow_boundary _ _ h,openChow_boundary _ _ hx,map_zero]

theorem same_group [CharZero k] [IsIntegral P] [IsIntegral V]
    {s : P ⟶ Spec (.of k)} [Smooth s] [QuasiCompact s] (v : QuasiProjective s)
    {t : V ⟶ Spec (.of k)} [Smooth t] (j : V ⟶ P) [IsPreimmersion j] [Flat j]
    (w : j ≫ₘ s = t) {d : ℤ} {x : Carrier V}
    (hx : x ∈ (corrected (B.canonical t)).M d) :
    ∃ y ∈ (corrected (B.canonical s)).M d, Work.T06.lift (openChow j 8) y = x := by
  have e : Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 (Spec (.of k)) :=
    Spec.map_id _
  exact group (same k) (same_dim k) (j:=j) (by rw [e,Category.comp_id,w])
    v (𝟙 _) (𝟙 _) (by rw [e,Category.id_comp]) hx

#print axioms open_comp
#print axioms same_group

end H4.Stacks433.EulerGeometry.Spread
end
