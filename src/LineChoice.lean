import LineLift
import LineParity
import PerpBasis
import RatWitt
import ChartPoint
import Converse

/-!
# The field of a generic line through a generic point

The first chart supplies fourteen independent parameters. The chart
on the orthogonal complement gives twelve more, and a free scale
completes a family of thirteen independent direction parameters.
-/

namespace Kap15.Line
open Subform
variable {F K L : Type} [Field F] [Field K] [Field L]

theorem standard_indep {m : ℕ} (b : Fin (m+3) → F)
    [Fact (∀ r : ChartFrac F m, r ^ 2 ≠ radicand b + 0*r)] :
    AlgebraicIndependent F (Hilbert.front (Hilbert.standard b)) := by
  unfold AlgebraicIndependent
  rw [Hilbert.eval_standard]
  exact Hilbert.inc_inj

set_option maxHeartbeats 900000 in
theorem residual_vector [CharZero K] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    (hi : IndexBound K 6 (EvenAlg a)) (hs : ¬Aniso a)
    (c : Fin 14 → K) (hc : ∀ i, c i ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (v : Fin 14 → L),
      v (Fin.last 13) ≠ 0 ∧ Q (fun i => algebraMap K L (c i)) v = 0 ∧
      13 ≤ rk K (Set.range v) ∧ OddNoPlane (fun i => algebraMap K L (a i)) := by
  have := chart_field (m := 11) c hc
  let E := Chart (m := 11) c
  let L := RatFunc E
  let u : Fin 14 → E := Hilbert.standard (m := 11) c
  let v := fun i => RatFunc.X * algebraMap E L (u i)
  have hl : u (Fin.last 13) = 1 := Hilbert.standard_last (m := 11) c
  have hq : Q (fun i => algebraMap K E (c i)) u = 0 := Hilbert.standard_quad (m := 11) hc
  have hr : 13 ≤ rk K (Set.range v) := scaled_rank hl (standard_indep (m := 11) c)
  refine ⟨L,inferInstance,inferInstance,v,?_,?_,hr,?_⟩
  · simp only [v,hl,map_one,mul_one]
    exact RatFunc.X_ne_zero
  · have hm := congrArg (algebraMap E L) hq
    rw [Qmap,map_zero] at hm
    unfold v
    rw [Qmul]
    simp only [IsScalarTower.algebraMap_apply K E L,hm,mul_zero]
  · have path : ChartPath K E (algebraMap K E) [14] :=
      ChartPath.cons (m := 11) c hc (ChartPath.nil E)
    intro M _ _ _ ho
    simp only [IsScalarTower.algebraMap_apply K E L]
    exact one_witt_rat_odd ha hi hs path ho

theorem direction [CharZero K] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    (hi : IndexBound K 6 (EvenAlg a)) (hs : ¬Aniso a)
    {b x : Fin 15 → K} (hb : ∀ i, b i ≠ 0) (hx : Q b x ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (d : Fin 15 → L),
      B (fun i => algebraMap K L (b i)) (fun i => algebraMap K L (x i)) d = 0 ∧
      Q (fun i => algebraMap K L (b i)) d = 0 ∧ d ≠ 0 ∧ 13 ≤ rk K (Set.range d) ∧
      OddNoPlane (fun i => algebraMap K L (a i)) := by
  obtain ⟨c,e,hc,he,hg⟩ := perp_basis hb hx
  obtain ⟨L,iL,j,v,hv,hq,hr,hn⟩ := residual_vector ha hi hs c hc
  obtain ⟨d,ho,hd,hd',hr'⟩ := lift_ray (b := b) (x := x) (e := e) hc he hg hv hq hr
  exact ⟨L,iL,j,d,ho,hd,hd',hr',hn⟩

end Kap15.Line
