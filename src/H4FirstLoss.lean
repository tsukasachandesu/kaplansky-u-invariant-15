import CountLoss
import DepthIndex
import LineObstruction
import CriticalLoss
import ThreeVerified

/-!
# H4 の最後の一段の必要条件

DivisionCase, GrowthCase, ValueCase の元モジュールを使う。等方化が起きると
仮定した同じ一段について、長さ、前後の指数と直前の 2 平面を同時に得る。
-/
namespace Kap15
variable {F : Type} [Field F] {f : K₀ →+* F} {b : Fin 16 → F}

/-- 直前の体が持つ付加条件。二次超曲面の関数体を加える回数はこの体までで数える。 -/
structure BeforeLoss (f : K₀ →+* F) : Prop where
  depth : ∀ n, ChartPath K₀ F f (List.replicate n 16) → 6 ≤ n
  matrix : MatrixCase (coeff f)
  plane : HasTwoPlane (coeff f)
  pfister : OddPfister (coeff f)

theorem BeforeLoss.history (h : BeforeLoss f) (hist : Reached F f) :
    ∃ n, 6 ≤ n ∧ ChartPath K₀ F f (List.replicate n 16) := by
  obtain ⟨n,path⟩ := hist.chart_length
  exact ⟨n,h.depth n path,path⟩

theorem beforeLoss (hist : Reached F f) (ha : Aniso (coeff f)) (hb : Aniso b)
    [hn : Fact (∀ t : Rat14 F, t ^ 2 ≠ rad b + 0*t)] (hp : Pencil (coeff f) b) :
    BeforeLoss f ∧ MatrixCase (coeff ((algebraMap F (Quad b)).comp f)) := by
  have := charZero_stage f
  have bad := hp.not_aniso hb
  have hi := index_tower hist
  have hm : MatrixCase (coeff f) := hi.resolve_left fun h =>
    bad (Hilbert.division_step (coeff_ne f) (anisotropic_coeff_ne_zero b hb) h)
  refine ⟨⟨?_,hm,hp.has_two_plane ha hb hi,hp.odd_pfister ha hb hi⟩,
    matrix_of_isotropic (Reached.extend hist b hb) bad⟩
  intro n h
  have : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m:=13) b + 0*t) := hn
  have step : ChartPath F (Quad b) (algebraMap F (Quad b)) [16] :=
    ChartPath.cons (m := 13) b (anisotropic_coeff_ne_zero b hb) (.nil _)
  have path : ChartPath K₀ (Quad b) ((algebraMap F (Quad b)).comp f)
      (List.replicate (n+1) 16) := by rw [List.replicate_add]; exact h.trans step
  have hl := path.length_of_loss coeff₀_ne (Seed.generic_even_division 15) bad
  omega

/-- 条件の一つでも成立しなければ、任意の 16 変数の異方形式で一段延長できる。 -/
theorem safe_of_not_beforeLoss (hist : Reached F f) (ha : Aniso (coeff f))
    (h : ¬ BeforeLoss f) (hb : Aniso b)
    [Fact (∀ t : Rat14 F, t ^ 2 ≠ rad b + 0*t)] :
    Aniso (coeff ((algebraMap F (Quad b)).comp f)) := by
  have := charZero_stage f
  exact aniso_of_no_pencil ha hb fun hp => h (beforeLoss hist ha hb hp).1

/-- H4 と同値な、実際の有限段に対する除外条件。 -/
def NoLatePencil : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (f : K₀ →+* F), Reached F f → Aniso (coeff f) →
    BeforeLoss f → ∀ b : Fin 16 → F, Aniso b →
    ∀ [Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t)],
    MatrixCase (coeff ((algebraMap F (Quad b)).comp f)) → ¬ Pencil (coeff f) b

theorem NoLatePencil.no_loss (h : NoLatePencil) : ¬ FirstLoss := by
  rintro ⟨F,inst,cz,f,b,hist,hi,ha,hb,hm,hp⟩
  have := notSquare hb
  exact h f hist ha (beforeLoss hist ha hb hp).1 b hb hm hp

end Kap15

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
open Kap15

set_option maxHeartbeats 2000000 in
theorem h4_iff_no_late_pencil : H4 ↔ NoLatePencil := by
  constructor
  · intro h F inst cz f hist ha info b hb hn hm hp
    obtain ⟨U,V,hu,hv,he,ho⟩ := hp
    unfold H4 at h
    have eq := h F f (by
      intro P h₀ step
      clear hu hv he ho hm info ha hb U V hn b
      induction hist with
      | base => exact h₀
      | @extend G i g prior c hc hns ih => exact @step G i g ih c hc hns)
        ha info.matrix b hb U V he ho
    exact hu (by rw [eq.1]; simp [normPoly])
  · intro h
    exact h4_of_aniso (no_first_loss_iff.mp h.no_loss)

#print axioms beforeLoss
#print axioms BeforeLoss.history
#print axioms safe_of_not_beforeLoss
#print axioms h4_iff_no_late_pencil
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
