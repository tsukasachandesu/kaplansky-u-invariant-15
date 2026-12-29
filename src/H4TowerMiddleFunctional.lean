import H4TowerMiddleAxes
import H4TowerMiddleRays
import H4EulerSixAtlas

/-! # 一次形式の係数を D_q R J とし、切断の値を閉点で計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.Two.Ground.TopNumbers
open H4.Work.T09 H4.Work.T09.Direct H4.FlagTests
namespace H4.Stacks433.EightNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

open H4.Work.T17 H4.Generic.Cycles.Low H4.LM.BaseChange H4.Tower.Cayley
namespace Middle
open H4.Stacks433.EulerGeometry
variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}} {r : ℕ}

variable {q : V → F} (v : Fin (r+1) → V → F)
    (π : X ⟶ S (FieldOf F 15)) (s : Homogeneous.Family X r)

def entry (q : V → F) (l : V) (i : Fin (r+1)) : FieldOf F 15 :=
  algebraMap F (FieldOf F 15) (q l) *
    Tower.Cayley.generic q (algebraMap F (FieldOf F 15) ∘ v i) l

def functional (q : V → F) : Homogeneous.Family X 14 :=
  fun l => ∑ i, EulerGeometry.constant π (entry v q l i) * s i

theorem functional_regular {ℒ : Line X} (hs : ∀ i, ℒ.IsSection (s i)) (l : V) :
    ℒ.IsSection (functional v π s q l) := by
  have e : functional v π s q l =
      fun t => ∑ i, X.presheaf.germ ⊤ t trivial (Segre.read π (entry v q l i)) * s i t := by
    funext t
    rw [functional,Finset.sum_apply]
    rfl
  rw [e]
  exact Two.Six.Local.combination _ hs _

def combination (b : F →+* E) (z : Fin (r+1) → E) : V → E :=
  ∑ i, z i • (b ∘ v i)

theorem combination_ne [CharZero E] (b : F →+* E) {z : Fin (r+1) → E}
    (li : LinearIndependent F v) (nz : z ≠ 0) : combination v b z ≠ 0 := by
  have := (RingHom.charZero_iff b.injective).mpr (inferInstance : CharZero E)
  have h := Kap15.Hilbert.OddSection.map_row_li li b
  exact fun e => nz (funext ((Fintype.linearIndependent_iff.mp h) z e))

theorem functional_eval [Algebra F L] (p : FieldOf F 15 →ₐ[F] L)
    (w : S L ⟶ X) (ew : CategoryStruct.comp w π = Gr.Curve.arrow p.toRingHom)
    (j : E →+* L) (b : F →+* E) (hb : j.comp b = algebraMap F L)
    (hq : ∀ i, q i ≠ 0) (z : Fin (r+1) → E) (c : L)
    (hv : ∀ i, EulerGeometry.atPoint w (s i) = c * j (z i)) (l : V) :
    EulerGeometry.atPoint w (functional v π s q l) =
      c * (algebraMap F L (q l) *
        Tower.Cayley.move (algebraMap F L ∘ q) (p ∘ parameter F 15)
          (j ∘ combination v b z) l) := by
  have e : j ∘ combination v b z = ∑ i, j (z i) • (algebraMap F L ∘ v i) := by
    ext k
    simp only [combination,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      map_sum,map_mul,← RingHom.comp_apply,hb]
  rw [functional,map_sum,e,map_sum,Finset.sum_apply,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,eval_scalar _ ew,hv,entry,map_mul,map_smul,Pi.smul_apply,smul_eq_mul]
  change p (algebraMap F (FieldOf F 15) (q l)) *
    (p ∘ Tower.Cayley.generic q (algebraMap F (FieldOf F 15) ∘ v i)) l * _ = _
  rw [p.commutes,generic_map hq p]
  ring

#print axioms functional_regular
#print axioms combination_ne
#print axioms functional_eval
end Middle
end H4.Stacks433.EightNine
end
