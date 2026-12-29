import H4BrauerFlags

/-! # 同じ四段の旗体に五次元部分空間と二重平面の式を作る -/
noncomputable section
open Kap15 QuadraticMap Kap15.PfTenKNWittSplitting
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {F K : Type} [Field F] [Field K]


def Plane (a : Fin 16 → K) : Prop :=
  ∃ (j : (K × (Fin 4 → K)) →ₗ[K] (Fin 16 → K)) (c : K),
    Function.Injective j ∧ c ≠ 0 ∧ ∀ t u, Diag a (j (t,u)) = c * t^2

private abbrev Ambient (K : Type) :=
  ((((Fin 8 → K) × (K × K)) × (K × K)) × (K × K)) × (K × K)

/-- 四つの双曲平面の一方の軸と、残余八変数の最初の対角軸。 -/
private def axes (K : Type) [Field K] : (K × (Fin 4 → K)) →ₗ[K] Ambient K where
  toFun x := ((((Pi.single 0 x.1,(x.2 0,0)),(x.2 1,0)),(x.2 2,0)),(x.2 3,0))
  map_add' := by
    intro x y
    simp [Prod.mk_add_mk,Pi.single_add]
  map_smul' := by
    intro c x
    simp [Prod.smul_mk]
    funext i
    simp [Pi.single_apply,mul_ite]

private theorem axes_inj : Function.Injective (axes K) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  simp only [axes,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk.injEq] at h
  have xy := congrFun h.1.1.1.1 0
  simp only [Pi.single_eq_same] at xy
  refine Prod.ext xy (funext fun i => ?_)
  fin_cases i
  · exact h.1.1.1.2.1
  · exact h.1.1.2.1
  · exact h.1.2.1
  · exact h.2.1

theorem plane_of_split {a : Fin 16 → K} (d : Fin 8 → K) (hd : ∀ i, d i ≠ 0)
    (e : (Diag a).IsometryEquiv (addPlane (addPlane (addPlane (addPlane (Diag d)))))) :
    Plane a := by
  refine ⟨e.symm.toLinearEquiv.toLinearMap.comp (axes K), d 0,
    e.symm.toLinearEquiv.injective.comp axes_inj,hd 0,?_⟩
  intro t u
  change Diag a (e.symm (axes K (t,u))) = _
  rw [e.symm.map_app]
  simp [axes,addPlane,Diag,weightedSumSquares_apply,Pi.single_apply,pow_two]

/-- 次数の計算と Brauer 類の制限には同じ体拡大を使う。 -/
theorem plane_flag {f : K₀ →+* F} (hist : Reached F f)
    (a : Fin 16 → F) (ha : Aniso a) [hn : Fact (∀ t : Rat14 F, t^2 ≠ rad a + 0*t)] :
    letI := charZero_stage f
    ∃ (L : Type) (_ : Field L) (g : Quad a →+* L),
      let p := g.comp (algebraMap F (Quad a))
      ChartPath (Quad a) L g [14,12,10] ∧ ChartPath F L p [16,14,12,10] ∧
      IndexBound L 3 (EvenAlg (fun i => p (coeff f i))) ∧
      H4Brauer.Restriction (coeff_ne f) p ∧ Plane (fun i => p (a i)) := by
  have := charZero_stage f
  have nz := anisotropic_coeff_ne_zero a ha
  have fact : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m:=13) a + 0*t) := hn
  have : NeZero (2 : Chart (m:=13) a) :=
    NeZero.nat_of_injective (n:=2) (algebraMap F (Chart (m:=13) a)).injective
  obtain ⟨c,hc,e⟩ := chart_residual (m:=13) a nz
  obtain ⟨L,inst,g,d,hg,hd,⟨u⟩⟩ := three_steps (m:=7) c hc
  obtain ⟨v⟩ := e.map g
  have path : ChartPath F L (g.comp (algebraMap F (Quad a))) [16,14,12,10] :=
    .cons (m:=13) a nz hg
  obtain ⟨bound,r⟩ := both_flags hist path
  exact ⟨L,inst,g,hg,path,bound,(H4Brauer.restriction_iff (coeff_ne f) _).mpr r,
    plane_of_split d hd (v.trans (u.prod (QuadraticMap.IsometryEquiv.refl _)))⟩

#check plane_flag
#print axioms plane_of_split
#print axioms plane_flag
end H4.Stacks433.TowerDelta
end
