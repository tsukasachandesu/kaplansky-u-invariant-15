import H4A5Whitney

/-! # A6　同型に沿う接束と補正基本類の比較 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A6
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [CompactSpace P]

variable {W Y : Source p} (j : Y.Y ⟶ W.Y) [IsIso j] (hj : j ≫ₘ W.f = Y.f)

omit [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] in
theorem iso_top : j (genericPoint Y.Y) = genericPoint W.Y := by
  obtain ⟨x,hx⟩ := j.surjective (genericPoint W.Y)
  exact (Specializes.antisymm
    (hx ▸ (genericPoint_specializes x).map j.continuous) (genericPoint_specializes _)).eq

include j in
theorem iso_height :
    Order.height (genericPoint Y.Y) = Order.height (genericPoint W.Y) := by
  rw [← iso_top j]
  exact (ResidueHeight.height_image (W.f ≫ₘ p) j _ (by
    rw [residueDegree_one]
    decide)).symm

include hj in
theorem cap_iso (M : Models p) (n : ℕ) (z : CH Y.Y 8) :
    closedPush j 8 (cap M projections Y n z) = cap M projections W n (closedPush j 8 z) := by
  have pb : IsPullback j (Y.f ≫ₘ p) (W.f ≫ₘ p)
      (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by
    change IsPullback _ _ _ (Spec.map (𝟙 (CommRingCat.of k)))
    rw [Spec.map_id]
    exact .of_horiz_isIso ⟨by rw [← Category.assoc,hj,Category.comp_id]⟩
  let A := (M W).1
  let B := (M Y).1
  obtain ⟨u⟩ := compare_models (j:=j) A B pb.w (by simp) (matched pb)
  have := source_noetherian p W
  have := source_noetherian p Y
  have := source_noetherian _ A.space
  have := source_noetherian _ B.space
  have : IsClosedImmersion u.r := MorphismProperty.of_isPullback u.square.flip inferInstance
  apply Todd.virtual_natural
  · intro d x
    change closedPush j 8 (chernT B ((projections Y).source _) d x) =
      chernT A ((projections W).source _) d (closedPush j 8 x)
    unfold chernT
    apply Todd.virtual_natural
    · intro r w
      exact map_zero _
    · intro r w
      have bc : flatPull A.space.f 8 (closedPush j 8 w) =
          closedPush u.r 8 (flatPull B.space.f 8 w) := by
        simpa only [properPush_eq_closedPush] using
          base_change u.square.flip (divisorCriterion_closed j) (divisorCriterion_closed u.r) 8 w
      unfold segreT
      rw [iso_height j]
      have a := A5.push_power (W:=W) (Y:=Y) j hj A.space B.space A.hyperplane B.hyperplane
        u.r u.proj_eq u.change ((projections W).source _) ((projections Y).source _)
        ((Order.height (genericPoint W.Y)).toNat + r) (flatPull B.space.f 8 w)
      rw [← bc] at a
      exact a
  · exact A5.target_push M (W:=W) (Y:=Y) j hj

include hj in
theorem fundamental_iso (M : Models p) :
    Work.T06.lift (closedPush j 8) (fundamental (chernData M) Y) =
      fundamental (chernData M) W := by
  rw [← tau_one,← tau_one,tau_move _ ((chernData M).cap Y) ((chernData M).cap W) (cap_iso (W:=W) (Y:=Y) j hj M)]
  apply congrArg
  change (closedPush j 8 (prime 8 (genericPoint Y.Y)),closedPush j 8 0,closedPush j 8 0) = _
  rw [map_zero,show closedPush j 8 (prime 8 (genericPoint Y.Y)) = prime 8 (j (genericPoint Y.Y))
    from closedPush_single _ _ _ _,iso_top]
  rfl

#print axioms fundamental_iso
end H4.Stacks433.A6
end
