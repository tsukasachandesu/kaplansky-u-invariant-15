import H4EulerSpreadPullback
import H4EulerSpreadSame

/-! # 補正付き群の開部分への制限 -/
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
open H4.Work.T06 H4.Stacks433.A3 Cotangent Low
variable {p : P ⟶ Spec (.of k)} {q : V ⟶ Spec (.of k)}
    [IsIntegral P] [IsIntegral V]
variable [CharZero k] [Smooth p] [Smooth q] [QuasiCompact q]
    (j : V ⟶ P) [IsOpenImmersion j] (w : j ≫ₘ p = q)

private theorem vanish {X : Scheme.{0}} [IsEmpty X] (z : CH X 8) : z = 0 := by
  suffices (AddMonoidHom.id (CH X 8)) = 0 from DFunLike.congr_fun this z
  apply ext_prime
  exact fun x => isEmptyElim x

include w in
theorem restrict_group {d : ℤ} {x : Carrier P}
    (hx : x ∈ (corrected (H4.Stacks433.B.canonical p)).M d) :
    Work.T06.lift (openChow j 8) x ∈ (corrected (H4.Stacks433.B.canonical q)).M d := by
  refine map_group _ _ _ ?_ hx
  intro W
  let a := pullback.fst W.f j
  let f := pullback.snd W.f j
  have pb : IsPullback a f W.f j := .of_hasPullback _ _
  rcases isEmpty_or_nonempty ↥(pullback W.f j : Scheme.{0}) with h | h
  · left
    have := source_noetherian p W
    let D := chernData (Cotangent.models p)
    have push (z : CH W.Y 8) : openChow j 8 (properPush W.f (D.descend W) 8 z) = 0 := by
      rw [Change.proper_open pb _ (Change.divisor_baseChange pb (D.descend W)),vanish (openChow a 8 z),map_zero]
    change Work.T06.lift _ ((corrected D.terms).gen W) = 0
    rw [← Work.T06.basic]
    let z := fundamental D W
    change (openChow j 8 (properPush W.f (D.descend W) 8 z.1),
      openChow j 8 (properPush W.f (D.descend W) 8 z.2.1),
      openChow j 8 (properPush W.f (D.descend W) 8 z.2.2)) = _
    rw [push,push,push]
    rfl
  right
  have e : f ≫ₘ q = a ≫ₘ W.f ≫ₘ p := by rw [← w,← Category.assoc,← pb.w,Category.assoc]
  let A : Source q := {
    Y := pullback W.f j, f := f
    integral := isIntegral_of_isOpenImmersion a
    smooth := by rw [e]; infer_instance
    qp := by
      obtain ⟨n,b,hi,he⟩ := W.qp
      exact ⟨n,a ≫ₘ b,inferInstance,by rw [Category.assoc,he,e]⟩ }
  have he : j ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    rw [show Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 (Spec (.of k)) from
      Spec.map_id _,Category.comp_id,w]
  exact ⟨A,(codim p q j _ he A W a pb).symm,
    generator (same k) (same_dim k) he (Cotangent.models p) (Cotangent.models q) A W pb⟩

#print axioms restrict_group

end H4.Stacks433.EulerGeometry.Spread
end
