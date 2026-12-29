import H4Eq10Auxiliary
import H4EulerSpreadDimension

/-! # 滑らかな整な源を一般点から延長し、積の第一射へ合成する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.LM H4.Stacks433.EulerGeometry
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
variable {E : Type} [Field E]
open ResidueHeight
variable [IsIntegral Z] (a : Spec (.of E) ⟶ Z) [IsDominant a] [Flat a] [IsPreimmersion a]
    (s : Z ⟶ Spec (.of k)) [IsProper s] (qs : QuasiProjective s)
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] (qp : QuasiProjective p)
    (v : Y ⟶ Spec (.of E)) (m : Y ⟶ X) (sq : IsPullback m v p (a ≫ₘ s))

include sq qp qs in
theorem extend_source (A : Source v) :
    ∃ (W : Source p) (r : W.Y ⟶ Z) (u : A.Y ⟶ W.Y),
      r ≫ₘ s = W.f ≫ₘ p ∧ u ≫ₘ W.f = A.f ≫ₘ m ∧
      IsPullback u (A.f ≫ₘ v) r a ∧ W.dim = (tr (a ≫ₘ s)).toNat + A.dim := by
  let l := pullback.fst p s
  let t := pullback.snd p s
  have hQ : IsPullback l t p s := .of_hasPullback _ _
  obtain ⟨j,hj,e⟩ : ∃ j : Y ⟶ pullback p s, IsPullback j v t a ∧ j ≫ₘ l = m :=
    ⟨_,sq.of_right' hQ,hQ.lift_fst _ _ _⟩
  have : Flat j := MorphismProperty.of_isPullback hj.flip inferInstance
  have : IsPreimmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
  obtain ⟨U,g,d,hg,ig,sd,w⟩ := smooth_open s a
  obtain ⟨C,u,hu⟩ := Spread.source (l ≫ₘ p) (quasiProjective_product p s qp qs) v j g d
    (by rw [w,← sq.w,← Category.assoc j,e]) A
  let W : Source p := {
    Y := C.Y
    f := C.f ≫ₘ l
    smooth := by rw [Category.assoc]; exact C.smooth
    compact := by rw [Category.assoc]; exact C.compact
    qp := by rw [Category.assoc]; exact C.qp }
  have hw : u ≫ₘ W.f = A.f ≫ₘ m := by
    change u ≫ₘ C.f ≫ₘ l = _
    rw [hu.w_assoc,e]
  refine ⟨W,C.f ≫ₘ t,u,?_,hw,hu.paste_vert hj,?_⟩
  · change _ = (C.f ≫ₘ l) ≫ₘ p
    rw [Category.assoc,Category.assoc,← hQ.w]
  · have : Flat u := MorphismProperty.of_isPullback hu.flip inferInstance
    have : IsPreimmersion u := MorphismProperty.of_isPullback hu.flip inferInstance
    exact Spread.heights (W.f ≫ₘ p) (A.f ≫ₘ v) u (a ≫ₘ s)
      (by rw [← Category.assoc,hw,Category.assoc,sq.w,Category.assoc])

#print axioms extend_source
end H4.Stacks433.Eq10
end
