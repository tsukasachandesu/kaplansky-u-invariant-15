import StablePerp
import LineChart

/-!
# A generic line and its reflection over the field of a two-step flag
-/

namespace Kap15.Line
open Subform

variable {K F : Type} [Field F] [Field K]

set_option maxHeartbeats 850000 in
theorem stable_vector [CharZero K] {j : K →+* K} {c : Fin 14 → K}
    (hc : ∀ k, c k ≠ 0) (hj : ∀ k, j (c k) = c k) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L),
      ChartPath K L (algebraMap K L) [14] ∧
      ∃ (v : Fin 14 → RatFunc L) (σ : RatFunc L →+* RatFunc L),
        v (Fin.last 13) ≠ 0 ∧ Q (fun i => algebraMap K (RatFunc L) (c i)) v = 0 ∧
        13 ≤ rk K (Set.range v) ∧
        (∀ z, σ (algebraMap K (RatFunc L) z) = algebraMap K _ (j z)) ∧
        ∀ k, σ (v k) = v k := by
  have := chart_field (m := 11) c hc
  let L := Chart (m := 11) c
  let E := RatFunc L
  let u : Fin 14 → L := Hilbert.standard (m := 11) c
  let v := fun i => RatFunc.X * algebraMap L E (u i)
  have hl : u (Fin.last 13) = 1 := Hilbert.standard_last (m := 11) c
  have hq : Q (fun i => algebraMap K L (c i)) u = 0 := Hilbert.standard_quad (m := 11) hc
  have hr : 13 ≤ rk K (Set.range v) := scaled_rank hl (standard_indep (m := 11) c)
  have path : ChartPath K L (algebraMap K L) [14] :=
    ChartPath.cons (m := 11) c hc (ChartPath.nil L)
  obtain ⟨τ,ht,hu⟩ := on_chart j (m := 11) hj
  obtain ⟨σ,ha,ht'⟩ := on_rat τ
  refine ⟨L,inferInstance,inferInstance,path,v,σ,?_,?_,hr,?_,?_⟩
  · simp only [v,hl,map_one,mul_one]
    exact RatFunc.X_ne_zero
  · have hm := congrArg (algebraMap L E) hq
    rw [Qmap,map_zero] at hm
    unfold v
    rw [Qmul]
    change _ * Q (fun i => algebraMap L E (algebraMap K L (c i))) (fun i => algebraMap L E (u i)) = 0
    rw [hm,mul_zero]
  · intro z
    rw [IsScalarTower.algebraMap_apply K L E,ha,ht,IsScalarTower.algebraMap_apply K L E]
  · intro i
    unfold v u
    rw [map_mul,ht',ha,hu]

set_option maxHeartbeats 850000 in
theorem stable_direction [CharZero K] {b x : Fin 15 → K}
    (hb : ∀ i, b i ≠ 0) (hx : ∀ i, x i ≠ 0) (hq : Q b x ≠ 0)
    {j : K →+* K} (hjb : ∀ i, j (b i) = b i) (hjx : Mirrors j x) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L),
      ChartPath K L (algebraMap K L) [14] ∧
      ∃ (d : Fin 15 → RatFunc L) (σ : RatFunc L →+* RatFunc L),
        B (fun i => algebraMap K (RatFunc L) (b i)) (fun i => algebraMap K _ (x i)) d = 0 ∧
        Q (fun i => algebraMap K (RatFunc L) (b i)) d = 0 ∧ d ≠ 0 ∧ 13 ≤ rk K (Set.range d) ∧
        (∀ z, σ (algebraMap K (RatFunc L) z) = algebraMap K _ (j z)) ∧ Mirrors σ d := by
  obtain ⟨c,e,hc,he,hg,hjc,hje⟩ := stable_perp hb hx hq hjb hjx
  obtain ⟨L,iL,aL,p,v,σ,hv,hq',hr,hs,hsv⟩ := stable_vector hc hjc
  let d := fun i => ∑ k, v k * algebraMap K (RatFunc L) (e k i)
  obtain ⟨h1,h2,h3,h4⟩ := lift_exact hc he hg hv hq' hr
  refine ⟨L,iL,aL,p,d,σ,h1,h2,h3,h4,hs,fun i => ?_⟩
  simp only [d,map_sum,map_mul,hsv,hs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [hje k i,map_mul,map_sign];ring

end Kap15.Line
#print axioms Kap15.Line.stable_direction
