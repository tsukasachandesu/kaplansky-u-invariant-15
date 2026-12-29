import H4A5LocalTest

/-! # A5　ファイバーの一般点で重複度を決めるイデアル -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000


open H4.Generic Hironaka Topology IsLocalRing
namespace Conormal
variable {k : Type} [Field k] {n m : ℕ}

variable {X Y Z U : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i]
    (π : Z ⟶ X) (ρ : U ⟶ Y) (r : U ⟶ Z) [IsClosedImmersion r]
    (sq : r ≫ₘ π = ρ ≫ₘ i)

theorem lies_above {x : Z} {y : Y} (e : π x = i y)
    {R : CommRingCat.{0}} [IsLocalRing R] (f : Spec R ⟶ Z) (h : x ⤳ f (center R))
    (van : vanishing h ≤ RingHom.ker (f.stalkMap (center R)).hom) :
    ∃ g : Spec R ⟶ Y, g ≫ₘ i = f ≫ₘ π := by
  apply factor
  have aux (w : X) (hw : i y ⤳ w) : Lies i w (vanishing hw) := by
    obtain ⟨v,hv,rfl⟩ := i.isClosedMap.specializingMap hw
    refine ⟨v,rfl,?_⟩
    change RingHom.ker (closedStalk i v) ≤ vanishing (hv.map i.continuous)
    rw [← closed_vanishing i hv]
    exact Ideal.comap_mono bot_le
  have hl : Lies i (π (f (center R))) (vanishing (h.map π.continuous)) := by
    have it (v : X) (a : v = i y) (k : v ⤳ π (f (center R))) :
        Lies i _ (vanishing k) := by subst v; exact aux _ k
    exact it _ e _
  obtain ⟨v,hv,hk⟩ := hl
  refine ⟨v,hv,hk.trans ?_⟩
  rw [← closed_vanishing,Scheme.Hom.stalkMap_comp]
  exact Ideal.comap_mono van

theorem kernel_of_lies (y : Y) {I : Ideal (LocalRing (i y))} (h : Lies i (i y) I) :
    RingHom.ker (i.stalkMap y).hom ≤ I := by
  obtain ⟨z,e,hz⟩ := h
  have eq : z = y := i.injective e
  subst z
  exact hz

private theorem map_max (y : Y) :
    (maximalIdeal _).map (i.stalkMap y).hom = maximalIdeal _ := by
  rw [← maximalIdeal_comap (i.stalkMap y).hom]
  exact Ideal.map_comap_of_surjective _ (i.stalkMap_surjective y) _

private theorem van_same {x z : X} (h : x ⤳ z) (e : x = z) :
    vanishing h = maximalIdeal (LocalRing z) := by
  subst x
  simp [vanishing,germ]

variable [Smooth ρ] [GeometricallyIntegral ρ] [IsLocallyNoetherian Y] [IsLocallyNoetherian U]

include sq in
theorem maximal_at_lift (y : Y) {x : Z} (e : π x = i y)
    (h : x ⤳ r (Flag.liftPoint ρ y))
    {I : Ideal (LocalRing (r (Flag.liftPoint ρ y)))} (hi : I ≠ ⊤)
    (van : vanishing h ≤ I) (lies : Lies r _ I) :
    I = maximalIdeal _ := by
  let t := Flag.liftPoint ρ y
  have ht : ρ t = y := Flag.projection _ _
  have hp : π x = π (r t) := by
    change π x = (r ≫ₘ π) t
    rw [sq,Scheme.Hom.comp_apply,ht,e]
  have m : (maximalIdeal _).map (π.stalkMap (r t)).hom ≤ I := by
    apply le_trans _ van
    rw [Ideal.map_le_iff_le_comap,closed_vanishing,van_same _ hp]
  have ht' : Flag.liftPoint ρ (ρ t) = t := by rw [ht]
  have hi' : (maximalIdeal _).map ((r ≫ₘ π).stalkMap t).hom = maximalIdeal _ := by
    rw [sq,Scheme.Hom.stalkMap_comp]
    change (maximalIdeal _).map ((ρ.stalkMap t).hom.comp (i.stalkMap (ρ t)).hom) = _
    rw [← Ideal.map_map,map_max]
    exact (Flag.conditions_of_geometricallyReduced ρ).localFiber ρ ht'
  have le : maximalIdeal _ ≤ I.map (r.stalkMap t).hom := by
    rw [← hi',Scheme.Hom.stalkMap_comp]
    change (maximalIdeal _).map ((r.stalkMap t).hom.comp (π.stalkMap (r t)).hom) ≤ _
    rw [← Ideal.map_map]
    exact Ideal.map_mono m
  have hker := kernel_of_lies r t lies
  refine le_antisymm (le_maximalIdeal hi) ?_
  have hv := Ideal.comap_mono (f:=(r.stalkMap t).hom) le
  rwa [maximalIdeal_comap,Ideal.comap_map_of_surjective' _ (r.stalkMap_surjective t),
    sup_eq_left.mpr hker] at hv

#print axioms maximal_at_lift

end Conormal
end H4.Stacks433.A5
end
