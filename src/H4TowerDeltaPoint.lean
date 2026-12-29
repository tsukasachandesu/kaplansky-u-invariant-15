import H4TowerDeltaAim

/-! # 同じ旗での切断と二次関数体の標準点 -/
noncomputable section
open Kap15 QuadraticMap Kap15.PfTenKNWittSplitting
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {F K : Type} [Field F] [Field K]

open AlgebraicGeometry CategoryTheory H4.LM H4.Generic.Cycles H4.Work.T04.Hyperplane
open H4.Work.FlagProbe.Plane
attribute [local instance] MvPolynomial.gradedAlgebra
open H4.Generic.Cycles.Product

abbrev hyper (K : Type) [Field K] [Infinite K] :=
  act K (bundle (𝟙 (projectiveSpace K 4)))

theorem cut_point [Infinite K] (A : CutData (eta K 4))
    (hA : A.cycle = Finsupp.single (edge K 3) 2) :
    A.classOf 0 = (2:ℤ) • prime 0 (edge K 3) ∧
    (hyper K ^ 3) (prime 0 (edge K 3)) = prime 0 (face K 4 4) ∧
    (hyper K ^ 3) (A.classOf 0) = (2:ℤ) • prime 0 (face K 4 4) ∧
    (hyper K ^ 4) (prime 0 (edge K 3)) = 0 ∧
    H4.Generic.Cycles.residueDegree (projectiveMap K 4) (face K 4 4) = 1 := by
  have cls : A.classOf 0 = (2:ℤ) • prime 0 (edge K 3) := by
    change cl 0 A.cycle = _
    rw [hA,cl_single]
  have e (r : ℕ) : (hyper K ^ r) (prime 0 (edge K 3)) =
      (hyper K ^ (r+1)) (prime 0 (eta K 4)) := by
    rw [pow_succ]
    exact congrArg (hyper K ^ r) (H4.Work.FlagProbe.Plane.power K 4 1 (by decide)).symm
  have ep := (e 3).trans (H4.Work.FlagProbe.Plane.power K 4 4 le_rfl)
  exact ⟨cls,ep,by rw [cls,map_zsmul,ep],(e 4).trans (excess K 4 5 (by decide)),
    by rw [face_degree K 4 4 le_rfl,if_pos rfl]⟩

open Kap15.Hilbert
variable (a : Fin 16 → F) [hn : Fact (∀ t : Rat14 F, t^2 ≠ rad a + 0*t)]

/-- 既に選んだ旗体で、第一列を二次関数体の標準点に指定する。 -/
theorem aimed_at [CharZero F] (ha : Aniso a) {L : Type} [Field L]
    (g : Quad a →+* L) (hplane : Plane (fun i => g (algebraMap F (Quad a) (a i)))) :
    let p := g.comp (algebraMap F (Quad a))
    ∃ (j : Inclusion L) (A : CutData (eta L 4)), Function.Injective j ∧
      Module.finrank L j.range = 5 ∧ A.eqn = quadEqn (fun i => p (a i)) j ∧
      A.cycle = Finsupp.single (edge L 3) 2 ∧
      column j 0 = fun i => g (standard (m:=13) a i) := by
  let p := g.comp (algebraMap F (Quad a))
  have : CharZero L := (RingHom.charZero_iff p.injective).mp inferInstance
  let v : Fin 16 → L := fun i => g (standard (m:=13) a i)
  have hv : v ≠ 0 := by
    intro h
    have t := congrFun h (Fin.last 15)
    change g (standard (m:=13) a (Fin.last (13+2))) = 0 at t
    rw [standard_last,map_one] at t
    exact one_ne_zero t
  have nz := anisotropic_coeff_ne_zero a ha
  have he : Diag (fun i => p (a i)) v = 0 := by
    have fact : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m:=13) a + 0*t) := hn
    have e := congrArg g (standard_quad (m:=13) (a:=a) nz)
    simpa only [Diag,weightedSumSquares_apply,smul_eq_mul,pow_two,map_sum,map_mul,map_zero,p,
      RingHom.comp_apply,v] using! e
  obtain ⟨j,c,hj,hc,eq,aim⟩ := plane_at (fun i => (map_ne_zero p).mpr (nz i)) hplane hv he
  obtain ⟨A,hA,ez⟩ := double_cycle (fun i => p (a i)) j hc eq
  refine ⟨j,A,hj,?_,hA,ez,?_⟩
  · rw [LinearMap.finrank_range_of_inj hj]
    simp [Module.finrank_prod]
  · change column j (Fin.castSucc (0 : Fin 4)) = _
    rw [column,Fin.snoc_castSucc]
    exact aim

/-- 射影四空間の第一列は、最初の段の一般点の十六座標そのもの。 -/
theorem aimed_cut {f : K₀ →+* F} (hist : Reached F f) (ha : Aniso a) :
    letI := charZero_stage f
    ∃ (L : Type) (_ : Field L) (g : Quad a →+* L),
      let p := g.comp (algebraMap F (Quad a))
      ChartPath (Quad a) L g [14,12,10] ∧ ChartPath F L p [16,14,12,10] ∧
      IndexBound L 3 (EvenAlg (fun i => p (Kap15.coeff f i))) ∧
      H4Brauer.Restriction (coeff_ne f) p ∧
      ∃ (j : Inclusion L) (A : CutData (eta L 4)), Function.Injective j ∧
        Module.finrank L j.range = 5 ∧ A.eqn = quadEqn (fun i => p (a i)) j ∧
        A.cycle = Finsupp.single (edge L 3) 2 ∧
        column j 0 = fun i => g (standard (m:=13) a i) := by
  have := charZero_stage f
  obtain ⟨L,inst,g,hg,hp,hi,hr,hplane⟩ := plane_flag hist a ha
  exact ⟨L,inst,g,hg,hp,hi,hr,aimed_at a ha g hplane⟩

#check aimed_at
#print axioms aimed_at
#check aimed_cut
#check cut_point
#print axioms cut_point
#print axioms aimed_cut
end H4.Stacks433.TowerDelta
end
