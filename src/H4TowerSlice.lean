import H4TowerProjection
import H4TowerPath

/-! # 式 (8) で必要なアフィン四次元切片

塔の実際の一段を固定し、余次元 2 の全射性を破る素点から
小さい斜体の条件を満たすアフィン四次元切片の素点を取り出す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.IncidenceChart
open H4.LM H4.LM.BaseChange H4Coordinates H4Coordinates.Cuts QuadricCycle.Chart
open H4.Work.T10 H4.Work.T10.Family
namespace H4.Tower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 530000
attribute [local instance] noethStage H4.Work.T09.Direct.integral_model

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (g : F →+* E)

open Kap15.H4Coordinates.Cuts.Pencil
variable {f g}


def SliceObstruction {k : ℕ} (a : Fin (k+11) → F) : Prop :=
  let K := Rational F (k+5)
  let c := diagonalValue (a 0) (firstPart (tail a))
  let b := lastPart (tail a)
  PreservesSmall F c ∧ (∀ i, b i ≠ 0) ∧
    ∃ x : Spec (.of (Model c (algebraMap F K ∘ b))), Order.coheight x = 2 ∧ prime 2 x ≠ 0

theorem slice_obstruction [CharZero F] {k : ℕ} (a : Fin (k+11) → F) (ha : ∀ i, a i ≠ 0)
    (bad : ¬ AffineTwoZeroAt 2 (firstAffine a)) : SliceObstruction a := by
  refine ⟨preserves_diagonal (Nat.le_add_left 5 k) (ha 0) (fun i => ha _),fun i => ha _,?_⟩
  by_contra! h
  exact bad (affineTwo_of_equiv (chartEquiv a).toRingEquiv
    (reduce_all _ (tail a) (fun i => ha _) h))

theorem slice_of_not_onto (q : Fin 16 → F) (hq : Aniso q)
    [hn : Fact (∀ t : Rat14 F, t ^ 2 ≠ rad q + 0*t)] {m : ℤ}
    (bad : ¬ Onto f (algebraMap F (Quad q)) m) :
    Aniso (extForm q (parameter f)) ∧ SliceObstruction (extForm q (parameter f)) := by
  have : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m:=13) q + 0*t) := hn
  let := (Spec.preimage (parameter f)).hom.toAlgebra
  have := charZero_stage f
  have : CharZero (model f).functionField := charZero_of_injective_algebraMap
    (algebraMap F (model f).functionField).injective
  obtain ⟨hi,t,ht,hp,_⟩ := one_bad q (anisotropic_coeff_ne_zero _ hq) m bad
  exact ⟨hi,slice_obstruction _ (anisotropic_coeff_ne_zero _ hi) (fun h => hp (h t ht))⟩

#print axioms slice_obstruction
#print axioms slice_of_not_onto
end H4.Tower
end
