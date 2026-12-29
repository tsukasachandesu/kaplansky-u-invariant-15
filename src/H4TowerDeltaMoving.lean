import H4TowerDeltaGraph
import H4BrauerFlags
import Mathlib.Tactic.LinearCombination

/-! # 四段の旗体上で動く等方四次元部分空間 -/
noncomputable section
open Kap15 QuadraticMap Kap15.PfTenKNWittSplitting
namespace H4.Stacks433.TowerDelta.Graph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {F K : Type} [Field F] [Field K]
variable (d : Fin 8 → K) (m : Fin 4 → Fin 8 → K) (b : Fin 4 → Fin 4 → K)
abbrev Space (K : Type) :=
  ((((Fin 8 → K) × (K × K)) × (K × K)) × (K × K)) × (K × K)

def pack (x v : Fin 4 → K) (w : Fin 8 → K) : Space K :=
  ((((w,(x 0,v 0)),(x 1,v 1)),(x 2,v 2)),(x 3,v 3))

private theorem z_add (x t : Fin 4 → K) : z m (x+t) = z m x + z m t := by
  funext i
  simp [z,add_mul,Finset.sum_add_distrib]

private theorem z_smul (r : K) (x : Fin 4 → K) : z m (r • x) = r • z m x := by
  funext i
  simp [z,mul_assoc,Finset.mul_sum]

def planeMap : (Fin 4 → K) →ₗ[K] Space K where
  toFun x := pack x (y d m b x) (z m x)
  map_add' x t := by
    have h : y d m b (x+t) = y d m b x + y d m b t := by
      funext i
      simp only [y,z_add,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
      ring
    rw [h,z_add]
    rfl
  map_smul' r x := by
    have h : y d m b (r • x) = r • y d m b x := by
      funext i
      simp only [y,z_smul,Pi.smul_apply,smul_eq_mul,mul_sub,mul_assoc,Finset.mul_sum]
      simp only [mul_left_comm r]
    rw [h,z_smul]
    rfl

theorem plane_inj : Function.Injective (planeMap d m b) := by
  intro x t h
  change pack x _ _ = pack t _ _ at h
  simp only [pack,Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1.1.1.2.1
  · exact h.1.1.2.1
  · exact h.1.2.1
  · exact h.2.1

theorem plane_zero (x : Fin 4 → K) :
    addPlane (addPlane (addPlane (addPlane (Diag d)))) (planeMap d m b x) = 0 := by
  have h := isotropic d m b x
  rw [Fin.sum_univ_four] at h
  change addPlane _ (pack x _ _) = 0
  simp only [pack,addPlane,prod_apply,hyperbolicPlane_apply,Diag,weightedSumSquares_apply,
    smul_eq_mul,← pow_two]
  linear_combination h

/-- 旗の存在証明に使った等長写像を残し、全パラメータで同じ体を使う。 -/
theorem moving_flag {f : K₀ →+* F} (hist : Reached F f)
    (a : Fin 16 → F) (ha : Aniso a) [hn : Fact (∀ t : Rat14 F, t^2 ≠ rad a + 0*t)] :
    letI := charZero_stage f
    ∃ (L : Type) (_ : Field L) (g : Quad a →+* L),
      let p := g.comp (algebraMap F (Quad a))
      ChartPath (Quad a) L g [14,12,10] ∧ ChartPath F L p [16,14,12,10] ∧
      IndexBound L 3 (EvenAlg (fun i => p (coeff f i))) ∧
      H4Brauer.Restriction (coeff_ne f) p ∧
      ∃ (d : Fin 8 → L) (e : (Diag (fun i => p (a i))).IsometryEquiv
        (addPlane (addPlane (addPlane (addPlane (Diag d)))))),
        (∀ k, d k ≠ 0) ∧ ∀ m b,
          let j := e.symm.toLinearEquiv.toLinearMap.comp (planeMap d m b)
          Function.Injective j ∧ ∀ x, Diag (fun i => p (a i)) (j x) = 0 := by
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
  let s := v.trans (u.prod (QuadraticMap.IsometryEquiv.refl _))
  refine ⟨L,inst,g,hg,path,bound,(H4Brauer.restriction_iff (coeff_ne f) _).mpr r,
    d,s,hd,fun m b => ⟨s.symm.toLinearEquiv.injective.comp (plane_inj d m b),?_⟩⟩
  intro x
  exact (s.symm.map_app (planeMap d m b x)).trans (plane_zero d m b x)

#check moving_flag
#print axioms plane_zero
#print axioms moving_flag
end H4.Stacks433.TowerDelta.Graph
end
