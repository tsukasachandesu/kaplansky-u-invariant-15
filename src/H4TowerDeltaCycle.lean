import H4TowerDeltaEquation
import H4FlagPlaneCut

/-! # 旗の五次元部分空間での二次切断を整数サイクルで計算する -/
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

/-- 射影空間の構造射から茎への係数写像。 -/
def toLocal (x : projectiveSpace K 4) : K →+* LocalRing x :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ (projectiveMap K 4).appTop ≫
    (projectiveSpace K 4).presheaf.germ ⊤ x trivial).hom

/-- 選んだ枠上で五本の列を代入した、もとの十六変数の二次式。 -/
def quadEqn (a : Fin 16 → K) (j : Inclusion K) (x : projectiveSpace K 4) : LocalRing x :=
  ∑ i, toLocal x (a i) *
    (∑ k, (sectionAt (𝟙 (projectiveSpace K 4)) k).eqn x * toLocal x (column j k i)) ^ 2

theorem double_cycle [Infinite K] (a : Fin 16 → K) (j : Inclusion K) {c : K}
    (hc : c ≠ 0) (he : ∀ t u, Diag a (j (t,u)) = c * t^2) :
    ∃ A : CutData (eta K 4), A.eqn = quadEqn a j ∧
      A.cycle = Finsupp.single (edge K 3) 2 := by
  let f := 𝟙 (projectiveSpace K 4)
  let s := sectionAt f (Fin.last 4)
  have hs : ∀ x, ∃ i : Fin 5, ∃ h : (bundle f).U x ≤ patch f i,
      s.coord x = H4.Work.T04.Hyperplane.coeff f h (Fin.last 4) :=
    fun x => ⟨idx f x,le_rfl,rfl⟩
  have hu := (unit_iff K (n:=3) s hs _).mpr (meets K 3)
  let A := s.data (eta K 4) hu
  let B := A.product A
  have eq (x : projectiveSpace K 4) : quadEqn a j x = toLocal x c * B.eqn x := by
    change quadEqn a j x = toLocal x c * (s.eqn x * s.eqn x)
    rw [← pow_two]
    exact cut_local a j he (toLocal x) (fun k => (sectionAt f k).eqn x)
  have uu (x : projectiveSpace K 4) := (isUnit_iff_ne_zero.mpr hc).map (toLocal x)
  let D : CutData (eta K 4) := {
    eqn := quadEqn a j
    generic := by
      intro y h
      rw [eq,map_mul]
      exact ((uu y).map _).mul (B.generic y h)
    avoids := by
      obtain ⟨U,hU,h⟩ := B.avoids
      refine ⟨U,hU,fun y hy => ?_⟩
      rw [eq]
      exact (uu y).mul (h y hy) }
  refine ⟨D,rfl,?_⟩
  have e : D.cycle = B.cycle := by
    apply CutData.change_equation
    intro y
    change Associated (quadEqn a j y) _
    rw [eq]
    exact associated_unit_mul_left _ _ (uu y)
  have hA : A.cycle = Finsupp.single (edge K 3) 1 := coordinate_cycle K s hs hu
  rw [e, CutData.product_cycle, hA, ← Finsupp.single_add]
  norm_num

/-- 二つの経路、指数の評価、二重切断に同じ旗体を使う。 -/
theorem flag_cut {f : K₀ →+* F} (hist : Reached F f)
    (a : Fin 16 → F) (ha : Aniso a) [hn : Fact (∀ t : Rat14 F, t^2 ≠ rad a + 0*t)] :
    letI := charZero_stage f
    ∃ (L : Type) (_ : Field L) (g : Quad a →+* L),
      let p := g.comp (algebraMap F (Quad a))
      ChartPath (Quad a) L g [14,12,10] ∧ ChartPath F L p [16,14,12,10] ∧
      IndexBound L 3 (EvenAlg (fun i => p (Kap15.coeff f i))) ∧
      H4Brauer.Restriction (coeff_ne f) p ∧
      ∃ (j : Inclusion L) (A : CutData (eta L 4)), Function.Injective j ∧
        Module.finrank L j.range = 5 ∧ A.eqn = quadEqn (fun i => p (a i)) j ∧
        A.cycle = Finsupp.single (edge L 3) 2 := by
  have := charZero_stage f
  obtain ⟨L,inst,g,hg,hp,hi,hr,j,c,hj,hc,he⟩ := plane_flag hist a ha
  let p := g.comp (algebraMap F (Quad a))
  have : CharZero L := (RingHom.charZero_iff p.injective).mp inferInstance
  obtain ⟨A,hA,eq⟩ := double_cycle (fun i => p (a i)) j hc he
  refine ⟨L,inst,g,hg,hp,hi,hr,j,A,hj,?_,hA,eq⟩
  rw [LinearMap.finrank_range_of_inj hj]
  simp [Module.finrank_prod]

#check flag_cut
#print axioms double_cycle
#print axioms flag_cut
end H4.Stacks433.TowerDelta
end
