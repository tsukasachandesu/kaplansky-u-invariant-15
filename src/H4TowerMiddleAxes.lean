import H4TowerMiddleTail
import H4TowerMiddleCayley

/-! # 四つの双曲対から動かす直線を選ぶ -/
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

theorem axes_of_pairs (p : Pairs (Kap15.coeff f) 6 4) (hr : r ≤ 3) :
    ∃ v : Fin (r+1) → V → F, LinearIndependent F v ∧
      ∀ (E : Type) [Field E] [CharZero E] (b : F →+* E) (x : Fin (r+1) → E),
        Diag (b ∘ Kap15.coeff f) (∑ i, x i • (b ∘ v i)) = 0 := by
  have := charZero_stage f
  let z := LinearMap.pi p.z
  let u := LinearMap.pi p.u
  let w := LinearMap.pi p.v
  let A := z.prod (u.prod w)
  have inj : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro x hx
    have h : A x = 0 := hx
    have hz : z x = 0 := congrArg Prod.fst h
    have hu : u x = 0 := congrArg (fun a => a.2.1) h
    have hw : w x = 0 := congrArg (fun a => a.2.2) h
    apply p.separate (RingHom.id F) (coeff_ne f) x
    · intro i
      exact (extend_map (RingHom.id F) (p.z i) x).trans (congrFun hz i)
    · intro i
      exact (extend_map (RingHom.id F) (p.u i) x).trans (congrFun hu i)
    · intro i
      exact (extend_map (RingHom.id F) (p.v i) x).trans (congrFun hw i)
  have sur : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod,V])).mp inj
  let j : Fin (r+1) ↪ Fin 4 := Fin.castLEEmb (by omega)
  choose v hv using fun i => sur (0,Pi.single (j i) 1,0)
  refine ⟨v,?_,?_⟩
  · apply LinearIndependent.of_comp u
    have h : u ∘ v = (Pi.basisFun F (Fin 4)) ∘ j :=
      funext fun i => by
        rw [Function.comp_apply,Function.comp_apply,Pi.basisFun_apply]
        exact congrArg (fun a => a.2.1) (hv i)
    rw [h]
    exact (Pi.basisFun F _).linearIndependent.comp _ j.injective
  · intro E _ _ b x
    have elim (l : Lin F) (hl : ∀ i, l (v i) = 0) :
        Rational.extend b l (∑ i, x i • (b ∘ v i)) = 0 := by
      simp only [map_sum,map_smul,extend_map,hl,map_zero,smul_zero,Finset.sum_const_zero]
    have hz (k) := elim (p.z k) fun i => congrFun (show z (v i) = 0 from congrArg Prod.fst (hv i)) k
    have hw (k) := elim (p.v k) fun i => congrFun (show w (v i) = 0 from
      congrArg (fun a => a.2.2) (hv i)) k
    rw [p.diagonal b,p.over_apply]
    simp [hz,hw]

theorem generic_map {q : V → F} (hq : ∀ i, q i ≠ 0) [Algebra F L]
    (p : FieldOf F 15 →ₐ[F] L) (v : V → F) :
    p ∘ Tower.Cayley.generic q (algebraMap F (FieldOf F 15) ∘ v) =
      Tower.Cayley.move (algebraMap F L ∘ q) (p ∘ parameter F 15) (algebraMap F L ∘ v) := by
  let a := algebraMap F L ∘ q
  let t := p ∘ parameter F 15
  let x := algebraMap F L ∘ v
  let y := p ∘ Tower.Cayley.generic q (algebraMap F (FieldOf F 15) ∘ v)
  have e : Equation a t x y := by
    have h := (generic_eq hq (algebraMap F (FieldOf F 15) ∘ v)).map p.toRingHom
    have eq (w : V → F) : p.toRingHom ∘ (algebraMap F (FieldOf F 15) ∘ w) =
        algebraMap F L ∘ w := funext fun i => p.commutes (w i)
    rw [eq q,eq v] at h
    exact h
  have m : (Matrix.diagonal a + skew t) *ᵥ y = (Matrix.diagonal a - skew t) *ᵥ x := by
    rw [add_mulVec,sub_mulVec]
    ext i
    have hi := e i
    change (skew t *ᵥ (x + y)) i = _ at hi
    rw [mulVec_add,Pi.add_apply] at hi
    simp only [Pi.add_apply,Pi.sub_apply,mulVec_diagonal]
    linear_combination hi
  have unit : IsUnit (Matrix.diagonal a + skew t).det :=
    shifted_unit hq ((independent F 15).map' p.injective)
  change y = (Matrix.diagonal a + skew t)⁻¹ *ᵥ ((Matrix.diagonal a - skew t) *ᵥ x)
  rw [← m,mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,one_mulVec]

#print axioms axes_of_pairs
#print axioms generic_map
end Middle
end H4.Stacks433.EightNine
end
