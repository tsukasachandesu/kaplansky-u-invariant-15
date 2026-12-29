import H4TowerMiddleFlag

/-! # 指数が低下した最終段における m₂ の整数係数

同じ体で 3H を取り出し、Q₆, Q₇, Q₈ の 2 を一つずつ先に除く。
分裂させるための追加拡大は使わない。
-/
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

open QuadraticMap

theorem pairs_three {a : Fin 9 → F}
    (h : SplitsThree (m:=8) (Kap15.coeff f) a) :
    Nonempty (Pairs (Kap15.coeff f) 8 3) := by
  classical
  obtain ⟨e⟩ := h
  let A := e.toLinearEquiv.toLinearMap
  let B := (LinearMap.fst F _ _).comp A
  let C := (LinearMap.fst F _ _).comp B
  let D := (LinearMap.fst F _ _).comp C
  let g : Fin 3 → (V → F) →ₗ[F] F × F :=
    ![(LinearMap.snd F _ _).comp C, (LinearMap.snd F _ _).comp B, (LinearMap.snd F _ _).comp A]
  let z : Fin 9 → Lin F := fun i => (LinearMap.proj i).comp D
  let u : Fin 3 → Lin F := fun i => (LinearMap.fst F F F).comp (g i)
  let v : Fin 3 → Lin F := fun i => (LinearMap.snd F F F).comp (g i)
  let d := fun i => if a i = 0 then 1 else a i
  let w := fun i => if a i = 0 then (0 : Lin F) else z i
  refine ⟨d,fun i => by by_cases hi : a i = 0 <;> simp [d,hi],
    w,u,v,?_⟩
  intro x
  have eq : (∑ i, d i * w i x ^ 2) = (∑ i, a i * z i x ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : a i = 0 <;> simp [d,w,hi]
  rw [eq,Fin.sum_univ_three]
  have t := e.map_app x
  simp only [Kap15.addPlane,prod_apply,
    Diag,weightedSumSquares_apply,smul_eq_mul,_root_.sq,
    A,B,C,D,z,u,v,g,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.fst_apply,LinearMap.snd_apply,
    LinearEquiv.coe_coe,IsometryEquiv.coe_toLinearEquiv,add_assoc] at t ⊢
  exact t.symm

theorem extract_two {a : Fin 9 → F} (h : SplitsThree (m:=8) (Kap15.coeff f) a)
    (x : CH (model f) 0) :
    ∃ y : CH (model f) 0, 4 * Rational.measure f 2 x = degreeOn f y := by
  obtain ⟨p⟩ := pairs_three f h
  have ev : EvenFrom f 6 := fun i hi z =>
    (reduce_exact 2 _).mp (partial_even _ p i (by omega) z)
  let z := TopNumbers.select f 5 x
  obtain ⟨y,hy⟩ := available_factor f ev [5,6,7] (Q f 4 (Q f 3 z))
  change Q f 8 (Q f 7 (Q f 6 (Q f 4 (Q f 3 z)))) = (8:ℤ) • y at hy
  have e := scaled_measure f 2 x
  change 32 * Rational.measure f 2 x =
    degreeOn f (Q f 8 (Q f 7 (Q f 6 (Q f 4 (Q f 3 z))))) at e
  rw [hy,map_zsmul,zsmul_eq_mul,Int.cast_id] at e
  exact ⟨y,by omega⟩

theorem two_of_eight {a : Fin 9 → F} (h : SplitsThree (m:=8) (Kap15.coeff f) a)
    (eight : ∀ z : CH (model f) 0, (8:ℤ) ∣ degreeOn f z) (x : CH (model f) 0) :
    (2:ℤ) ∣ Rational.measure f 2 x := by
  obtain ⟨y,hy⟩ := extract_two f h x
  have := eight y
  omega

theorem flag_two_of_eight {g : F →+* E} (hist : Reached F f)
    (path : ChartPath F E g [16,14,12,10]) {K : Type} [Field K] (b : E →+* K)
    {a : Fin 9 → K} (h : SplitsThree (m:=8) (Kap15.coeff (b.comp (g.comp f))) a)
    (eight : ∀ z : CH (model (b.comp (g.comp f))) 0, (8:ℤ) ∣ degreeOn (b.comp (g.comp f)) z)
    (x : CH (model (g.comp f)) 0) :
    (2:ℤ) ∣ (splitTests (g.comp f)).D 2 (restriction (g.comp f) 0 x) := by
  rw [flag_row_two f hist path,← measure_map (g.comp f) b]
  exact two_of_eight (b.comp (g.comp f)) h eight _

#check extract_two
#check two_of_eight
#check flag_two_of_eight
#print axioms pairs_three
#print axioms extract_two
#print axioms two_of_eight
#print axioms flag_two_of_eight
end H4.Stacks433.EightNine
end
