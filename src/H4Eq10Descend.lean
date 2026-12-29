import H4Eq10Branches

/-! # 平面の余分な一式を消去し、三つの線形式を各成分で独立に切る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)} {L : Line X}
    {d : Fin 8 → k} {a : Axis → Values X} {i : Y ⟶ X}
open EulerGeometry.Spread Transverse
variable {c : Fin 3 → k}
open LocalCut Hironaka H4.Work.T17 H4.LM.BaseChange
open scoped Classical
open H4.Work.T06
variable {ι : Type} {P : Scheme.{0}} {q : P ⟶ Spec (.of k)}
open Transverse

set_option maxHeartbeats 85000 in
theorem Transverse.Free.quotient {R S τ : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    {a : ι ⊕ τ → R} (h : Free a)
    (ker : RingHom.ker f = Ideal.span (Set.range (a ∘ Sum.inl))) :
    Free (fun j => f (a (.inr j))) := by
  have := hf.isLocalHom
  intro i I hi
  let M := Ideal.span (a '' {Sum.inr i}ᶜ)
  have hk : RingHom.ker f ≤ M := by
    rw [ker,Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact Ideal.subset_span ⟨.inl j,by simp,rfl⟩
  have hm : I ≤ M.map f := by
    refine hi.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨j,hj,rfl⟩
    exact Ideal.mem_map_of_mem f (show a (.inr j) ∈ M from Ideal.subset_span
      ⟨.inr j,fun e => hj (Sum.inr.inj e),rfl⟩)
  obtain ⟨hn,ne⟩ := h (.inr i) M le_rfl
  refine ⟨show a (.inr i) ∈ Ideal.comap f (maximalIdeal S) by
    rw [maximalIdeal_comap]; exact hn,fun bad => ne ?_⟩
  have hb : a (.inr i) ∈ (Ideal.map f (M ⊔ maximalIdeal R ^ 2)).comap f := by
    rw [Ideal.map_sup,Ideal.map_pow,map_maximalIdeal_of_surjective _ hf]
    change f (a (.inr i)) ∈ M.map f ⊔ maximalIdeal S ^ 2
    exact (sup_le_sup hm (le_refl (maximalIdeal S ^ 2))) bad
  rw [Ideal.comap_map_of_surjective _ hf,← RingHom.ker_eq_comap_bot,
    sup_eq_left.mpr (hk.trans le_sup_left)] at hb
  exact hb

theorem on_plane [IsClosedImmersion i] (e : Plane.Equations i (planeEq a)) (y : Y) :
    i y ∈ locus (planeEq a) :=
  fun l u => (u.map (i.stalkMap y).hom).ne_zero (e.zero y l)

def restricted (i : Y ⟶ X) (s : ι → Values X) : ι → Values Y :=
  fun j => EulerGeometry.read i (s j)

theorem locus_restricted (i : Y ⟶ X) (s : ι → Values X) :
    locus (restricted i s) = i ⁻¹' locus s := by
  ext y
  simp only [locus,Set.mem_ofPred_eq,Set.mem_preimage,restricted,EulerGeometry.read,isUnit_map_iff]

theorem compare_free [IsClosedImmersion i] (h : GeneralPosition p L d a c)
    (e : Plane.Equations i (planeEq a)) (y : Y) (hy : y ∈ locus (restricted i (lines p a c))) :
    Free (fun j => restricted i (lines p a c) j y) := by
  rw [locus_restricted] at hy
  have hz : i y ∈ comparison p a c := ⟨on_plane e y,hy⟩
  have hx := compare_pivot h.toGrid hz
  have hs : i y ∈ locus (secant p a c) := by rw [secant_union h.toGrid]; exact Or.inl hz
  exact (h.compare (i y) hx hs).quotient (i.stalkMap y).hom (i.stalkMap_surjective y)
    ((e y).trans (h.pivot_span hx))

#print axioms compare_free
end H4.Stacks433.Eq10
end
