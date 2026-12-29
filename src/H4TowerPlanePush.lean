import H4TowerPlaneSeven
import H4EulerGroundDegrees
import H4A5Target
import H4EulerFormula

/-! # 法 2 の台から接束のモーメントを係数の約分なしで決定する
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
variable {p : X ⟶ Spec (.of k)} [Smooth p] [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X]
    (A D : Source p) [Smooth A.f] [GeometricallyIntegral A.f]
    [Smooth D.f] [GeometricallyIntegral D.f]
    (H : Line A.Y) (G : Line D.Y) (j : D.Y ⟶ A.Y) [IsClosedImmersion j]
    (eq : CategoryStruct.comp j A.f = D.f)
    (hc : Nonempty (Cycles.Frames.FrameChange (frames G) (frames (H.pull j))))
    {r : ℕ} (ca : Fiber.Charts p A.f (frames H) (r+7))
    (cd : Fiber.Charts p D.f (frames G) r)
include eq hc in
/-- A5.push_power を同じ底の二つの射影束と任意の係数に適用する形。 -/
theorem send_closed (m : ℤ) (t : ℕ) (x : CH D.Y m) :
    sendAt m A ((c₁ A m H ^ t) (closedPush j m x)) =
    sendAt m D ((c₁ D m G ^ t) x) := by
  have := source_noetherian p D
  have := source_noetherian p A
  have qp : QuasiProjective (CategoryStruct.comp j (CategoryStruct.comp A.f p)) := by
    rw [← Category.assoc,eq]
    exact D.qp
  have line : c₁ D m G = Work.T06.first (H.pull j) qp m := by
    obtain ⟨h⟩ := hc
    apply ext_prime
    intro y
    unfold c₁ Work.T06.first
    rw [Work.T04.first_prime,Work.T04.first_prime]
    exact (Frames.firstPrime_invariant _ h m y).symm
  have pow : closedPush j m ((c₁ D m G ^ t) x) =
      (c₁ A m H ^ t) (closedPush j m x) := by
    rw [line]
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ',pow_succ']
      exact (first_closed H A.qp m j qp _).trans (congrArg (c₁ A m H) ih)
  let da := Work.T03.descend p A
  have h : properPush (CategoryStruct.comp j A.f) ((divisorCriterion_closed j).comp _ _ da) m =
      properPush D.f (Work.T03.descend p D) m := by simp only [eq]
  rw [properPush_comp j A.f (divisorCriterion_closed j) da,properPush_eq_closedPush j] at h
  rw [← pow]
  exact DFunLike.congr_fun h _

include ca cd in
theorem generic_seven :
    Order.coheight (j (genericPoint D.Y)) = (7:ℕ) := by
  have hk := Fiber.relative_dim A H ca
  have hl := Fiber.relative_dim D G cd
  apply (Low.codim_iff (CategoryStruct.comp A.f p) _ 7).mp
  unfold Corrected.pointCodim
  rw [ResidueHeight.height_image (CategoryStruct.comp A.f p) j _ (by
    have e : residueDegree j (genericPoint D.Y) = 1 := residueDegree_closed j _
    rw [e]; decide)]
  unfold A4.RelativeDim at hk hl
  omega

include ca cd eq hc in
theorem moments_seven
    (supp : ∃ a : ℤ, (c₁ A 2 H ^ 7) (prime 2 (genericPoint A.Y)) =
      a • prime 2 (j (genericPoint D.Y))) (i : ℕ) :
    seriesAt 2 A H (r+7) i (prime 2 (genericPoint X)) =
    seriesAt 2 D G r i (prime 2 (genericPoint X)) := by
  have := source_noetherian p A
  have := source_noetherian p D
  obtain ⟨a,ha⟩ := supp
  have hp : closedPush j 2 (prime 2 (genericPoint D.Y)) =
      prime 2 (j (genericPoint D.Y)) := closedPush_single j 2 _ 1
  have power (s : ℕ) : momAt 2 A H (s+7) (prime 2 (genericPoint X)) =
      a • momAt 2 D G s (prime 2 (genericPoint X)) := by
    change sendAt 2 A ((c₁ A 2 H ^ (s+7)) (flatPull A.f 2 _)) =
      a • sendAt 2 D ((c₁ D 2 G ^ s) (flatPull D.f 2 _))
    rw [flatPull_top,flatPull_top,pow_add]
    change sendAt 2 A ((c₁ A 2 H ^ s) ((c₁ A 2 H ^ 7) (prime 2 (genericPoint A.Y)))) = _
    rw [ha,← hp,
      map_zsmul,map_zsmul,send_closed A D H G j eq hc]
  have base := power r
  rw [(normalized_at 2 A H ca.fibers).2,(normalized_at 2 D G cd.fibers).2] at base
  rw [seriesAt,seriesAt,show r+7+i = r+i+7 by omega,power,← map_zsmul,← base]

#print axioms send_closed
#print axioms generic_seven
#print axioms moments_seven
end H4.Stacks433.Plane
end
