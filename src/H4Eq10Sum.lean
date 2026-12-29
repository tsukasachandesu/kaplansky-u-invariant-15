import H4Eq10Pairs
import H4Eq10Multiplicity
import H4Eq10Compare
import H4Eq10Branches
import H4Eq10Twist

/-! # 平面の全成分の補正順像を加え、指定点の補正順像を得る -/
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
open H4.LM.Truncated H4.LM.Corrected

variable [CharZero k] [IsIntegral P] [Smooth q] (W B : Source q)
    (b : B.Y ⟶ W.Y) [IsClosedImmersion b] {g : Y ⟶ W.Y} [IsClosedImmersion g]
    {M : Line W.Y} {u : Axis → Values W.Y}
    (h : GeneralPosition (W.f ≫ₘ q) M d u c)
    (eq : IsZeroScheme g (planeEq u))

include h eq in
theorem slice_mem :
    letI := source_noetherian q W
    sliceImage W M (reduced (Set.range g)) ∈ (group q).M (codim W + 11) := by
  have := source_noetherian q W
  have := h.plane_smooth eq
  have eg : Plane.Equations g (planeEq u) := eq.ideal (L:=M) (fun l => h.regular (planeId l))
  rw [reduced_sum g.isClosedMap.isClosed_range,map_sum]
  apply Submodule.sum_mem
  intro z hz
  have mx := supported g.isClosedMap.isClosed_range hz
  obtain ⟨J,r,hr,base,gen,_,ker⟩ := piece W eg mx
  have dim := piece_dim W r gen (n:=11) (plane_codim h eq mx)
  obtain ⟨x,s,hx,hs,sp,ke,orth⟩ := plane_pair h.toGrid ker
  rw [← gen,slice_gen W J r base dim hx hs sp ke orth (.inl ⟨rfl,axis_power W J r h ker⟩)]
  exact Submodule.subset_span ⟨J,0,by decide,by unfold Corrected.codim; omega,rfl⟩

include h in
theorem marked_gen (m : Marked u b) (base : b ≫ₘ W.f = B.f) (dim : W.dim = B.dim + 14) :
    pushPhi W (prime 8 (b (genericPoint B.Y))) = (group q).gen B := by
  obtain ⟨x,s,hx,hs,sp,ke,orth⟩ := point_pair h.toGrid m
  exact point_gen W B b base dim hx hs sp ke orth rfl (pole_power W B b h.toGrid m)

include h eq in
theorem combined (m : Marked u b) (base : b ≫ₘ W.f = B.f) (dim : W.dim = B.dim + 14)
    (hd : d 0 ≠ 0) :
    ∃ (U : (group q).M (codim W + 11)) (R : Carrier P),
      cut W M = (2:ℤ) • R + (22:ℤ) • S P ((group q).gen B) ∧
      U.val = R + (12:ℤ) • S P ((group q).gen B) := by
  have := source_noetherian q W
  have dbl := double_power W h eq hd
  have cp := compare_point _ _ _ _ _ dbl (triple_power W h eq) (secant_power W B b h m dim)
  refine ⟨⟨_,slice_mem W h eq⟩,pushPhi W (reduced (Set.range g)),?_,?_⟩
  · rw [cut_formula W M _ dbl (fourth_power W h eq),cp,marked_gen W B b h m base dim]
  change sliceImage _ _ _ = _
  rw [slice_formula,cp,marked_gen W B b h m base dim]

#print axioms slice_mem
#print axioms marked_gen
#print axioms combined
end H4.Stacks433.Eq10
end
