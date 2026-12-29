import ChartBase

/-!
# The two towers needed to restrict a rational class to the residual 9-form

The second order gives a field where one starts the 10-dimensional step
with a maximal even Clifford algebra. The field reached by the first order
maps to the end of that step over the original field.
-/

namespace Kap15
open PfTenKNWittBaseChange

variable {K L : Type} [Field K] [Field L]

theorem SplitsThree.map [NeZero (2 : K)] {m : ℕ} {a : Fin (m+7) → K} {c : Fin (m+1) → K}
    (h : SplitsThree a c) (p : K →+* L) :
    SplitsThree (m := m) (fun i => p (a i)) (fun i => p (c i)) := by
  letI : Algebra K L := p.toAlgebra
  letI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨e⟩ := h
  exact ⟨(baseChangeDiagonal (E := L) a).symm.trans
    ((baseChangeIsometry (E := L) e).trans
      (planeBase (planeBase (planeBase (baseChangeDiagonal (E := L) c)))))⟩

/-- A compatible restriction for any 16,14,12,10 path. The form in the
middle row is a 9-form over E. Its scalar extension to T is the residual
form obtained after removing three hyperbolic planes from the original. -/
def RestrictionNine (a : Fin 15 → K) (p : K →+* L) : Prop :=
  ∃ (E T : Type) (_ : Field E) (_ : Field T) (u : K →+* E)
    (v : E →+* T) (j : L →+* T) (c : Fin 9 → E),
    ChartPath K E u [15,13,11,16,14,12] ∧ ChartPath E T v [10] ∧
    (∀ x, j (p x) = v (u x)) ∧ (∀ i, c i ≠ 0) ∧ NoZeroDivisors (OddEven (n := 4) c) ∧
    SplitsThree (m := 8) (fun i => u (a i)) c ∧
    SplitsThree (m := 8) (fun i => j (p (a i))) (fun i => v (c i))

theorem restriction_nine [NeZero (2 : K)] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    (hi : LargeIndex a) {p : K →+* L} (hp : ChartPath K L p [16,14,12,10]) :
    RestrictionNine a p := by
  obtain ⟨D, _, f, b, hf, hb, hsplit, hdiv⟩ := q_flag ha hi
  have := hf.neTwo
  obtain ⟨T, instT, j, s, hs, hsq⟩ := hp.base_change f
  obtain ⟨E, instE, r, v, hr, hv, he⟩ := ChartPath.split (ds := [16,14,12]) (es := [10]) hs
  subst s
  have := hr.neTwo
  let c : Fin 9 → E := fun i => r (b i)
  have hdiag := hsplit.map r
  refine ⟨E, T, instE, instT, r.comp f, v, j, c, hf.trans hr, hv, hsq,
    fun i => (map_ne_zero r).mpr (hb i), residual_nine b hb hdiv hr, hdiag, ?_⟩
  have heq : (fun i => j (p (a i))) = (fun i => v (r (f (a i)))) := funext fun i => hsq _
  rw [heq]
  exact hdiag.map v

theorem both_flags {f : K₀ →+* K} (hist : Reached K f) {p : K →+* L}
    (hp : ChartPath K L p [16,14,12,10]) :
    IndexBound L 3 (EvenAlg (fun i => p (coeff f i))) ∧ RestrictionNine (coeff f) p := by
  have := charZero_stage f
  exact ⟨flag_bound_of_reached hist hp, restriction_nine (coeff_ne f) (index_tower hist) hp⟩

set_option maxHeartbeats 600000 in
/-- The 16-flag starts at the specified field extension K → Quad b. -/
theorem s_flag [NeZero (2 : K)] (b : Fin 16 → K) (hb : ∀ i, b i ≠ 0)
    [Fact (∀ t : Rat14 K, t^2 ≠ rad b + 0*t)] :
    ∃ (L : Type) (_ : Field L) (g : Quad b →+* L),
      ChartPath (Quad b) L g [14,12,10] ∧
      ChartPath K L (g.comp (algebraMap K (Quad b))) [16,14,12,10] := by
  have hchart := chart_field (m := 13) b hb
  haveI : NeZero (2 : Chart (m := 13) b) :=
    NeZero.nat_of_injective (n := 2) (algebraMap K (Chart (m := 13) b)).injective
  obtain ⟨c, hc, _⟩ := chart_residual (m := 13) b hb
  obtain ⟨L, instL, g, d, hg, _, _⟩ := three_steps (m := 7) c hc
  exact ⟨L, instL, g, hg, ChartPath.cons (m := 13) b hb hg⟩

end Kap15
