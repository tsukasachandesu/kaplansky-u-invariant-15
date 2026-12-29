import H4TowerMiddleProduct

/-! # 第五の読み取りを指数 8 の下で部分束の二つの作用に帰着する -/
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


private theorem expanded {R : Type} [Ring R] (a : ℕ → R) :
    2*a 6 - 2*a 1*a 5 + 2*a 2*a 4 =
    (a 6 - a 1*a 5 + a 2*a 4) + (a 6 - a 1*a 5 + a 2*a 4) := by
  simp only [two_mul,add_mul]
  abel

theorem square_even (x : CH (model f) 0) :
    ∃ b : CH (model f) 0, Q f 3 (Q f 3 x) = b + b := by
  let a := op f
  let t := a 6 - a 1 * a 5 + a 2 * a 4
  have e := Two.Ground.Split.quotient_six f
  change 2*a 6 - 2*a 1*a 5 + 2*a 2*a 4 - a 3^2 = 0 at e
  have h : a 3 * a 3 = t + t := by
    rw [← sq, ← sub_eq_zero.mp e]
    exact expanded a
  exact ⟨t x, DFunLike.congr_fun h x⟩

theorem middle_degree (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f))) (z : CH (model f) 0) :
    (8:ℤ) ∣ degreeOn f (Q f 4 (Q f 3 (Q f 1 z))) -
      (degreeOn f (Two.Ground.U f 4 (Q f 1 (Q f 3 z))) +
       degreeOn f (Two.Ground.U f 3 (Two.Ground.U f 2 (Q f 3 z)))) := by
  have e := DFunLike.congr_fun (middle_product f) z
  change Q f 4 (Q f 3 (Q f 1 z)) = Two.Ground.U f 4 (Q f 1 (Q f 3 z)) +
    Two.Ground.U f 3 (Two.Ground.U f 2 (Q f 3 z)) +
    Two.Ground.U f 2 (Q f 3 (Q f 3 z)) at e
  obtain ⟨b,hb⟩ := square_even f z
  have h : (4:ℤ) ∣ degreeOn f (Two.Ground.U f 2 b) :=
    IndexDegree.model_degree f _ idx _
  rw [e,hb,map_add,map_add,map_add,map_add]
  omega

theorem middle_extract (p : Pairs (Kap15.coeff f) 6 4) (x : CH (model f) 0) :
    ∃ z : CH (model f) 0, 4 * Rational.measure f 5 x =
      degreeOn f (Q f 4 (Q f 3 (Q f 1 z))) := by
  have ev : EvenFrom f 5 := fun i hi y =>
    (reduce_exact 2 _).mp (partial_even _ p i (by omega) y)
  let y := TopNumbers.select f 5 x
  obtain ⟨z,hz⟩ := available_factor f ev [4,6,7] y
  change Q f 8 (Q f 7 (Q f 5 y)) = (8 : ℤ) • z at hz
  have move (i : ℕ) (t : CH (model f) 0) :
      Q f 8 (Q f 7 (Q f 5 (Q f i t))) = Q f i (Q f 8 (Q f 7 (Q f 5 t))) := by
    have e : Commute (op f 8 * op f 7 * op f 5) (op f i) :=
      ((TopNumbers.commute f 8 i).mul_left (TopNumbers.commute f 7 i)).mul_left
        (TopNumbers.commute f 5 i)
    exact DFunLike.congr_fun e.eq t
  refine ⟨z,?_⟩
  have e := scaled_measure f 5 x
  change 32 * Rational.measure f 5 x =
    degreeOn f (Q f 8 (Q f 7 (Q f 5 (Q f 4 (Q f 3 (Q f 1 y)))))) at e
  rw [move,move,move,hz,map_zsmul,map_zsmul,map_zsmul,map_zsmul,zsmul_eq_mul,Int.cast_id] at e
  omega

/-- 一つの部分分裂体で全ての入力を処理できる。次数の二項は同じ z から取る。 -/
theorem middle_over (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f))) :
    ∃ (K : Type) (_ : Field K) (b : F →+* K),
      IndexBound K 3 (EvenAlg (Kap15.coeff (b.comp f))) ∧
      Nonempty (Pairs (Kap15.coeff (b.comp f)) 6 4) ∧
      ∀ x : CH (model f) 0, ∃ z : CH (model (b.comp f)) 0,
        let k := b.comp f
        (8:ℤ) ∣ 4 * (Rational.measure f 5 x + Rational.measure f 7 x) -
          (degreeOn k (Two.Ground.U k 4 (Q k 1 (Q k 3 z))) +
           degreeOn k (Two.Ground.U k 3 (Two.Ground.U k 2 (Q k 3 z)))) := by
  obtain ⟨K,_,b,hb,⟨p⟩⟩ := partial_split f idx 6 4 (by decide) (by decide)
  refine ⟨K,_,b,hb,⟨p⟩,fun x => ?_⟩
  obtain ⟨z,hz⟩ := middle_extract _ p (baseRes f b 0 x)
  rw [measure_map] at hz
  have h := middle_degree _ hb z
  have d := seven f idx x
  refine ⟨z,?_⟩
  dsimp only
  omega

#print axioms square_even
#print axioms middle_degree
#print axioms middle_extract
#print axioms middle_over
end H4.Stacks433.EightNine
end
