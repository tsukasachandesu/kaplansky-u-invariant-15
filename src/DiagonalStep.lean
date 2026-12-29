import SplitStep
import Plane
import Flags

/-!
# A diagonal residual form over the actual quadric chart
-/

namespace Kap15
open QuadraticMap PfTenKNWittSplitting PfTenKNWittBaseChange

variable {F : Type} [Field F] {m : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean#L2206-L2225 (via LTS Wiki)
-- Credit: @xdaybreakerx
theorem diagonal_nondegenerate [Invertible (2 : F)] {I : Type*} [Fintype I] (a : I → F)
    (ha : ∀ i, a i ≠ 0) : (weightedSumSquares F a).Nondegenerate := by
  classical
  apply nondegenerate_polar_iff.mp
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (fun x y => (polar_comm (weightedSumSquares F a) y x).trans)).mpr
  intro x hx
  funext i
  have h := hx (Pi.single i 1)
  rw [polarBilin_apply_apply] at h
  have he : polar (weightedSumSquares F a) x (Pi.single i 1) = 2 * a i * x i := by
    simp only [polar, weightedSumSquares_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (Invertible.ne_zero _) (ha i))

abbrev Diag {n : ℕ} (a : Fin n → F) := weightedSumSquares F a

theorem split_diagonal [Invertible (2 : F)] {a : Fin (m+3) → F} (ha : ∀ i, a i ≠ 0)
    (h : ∃ x : Fin (m+3) → F, x ≠ 0 ∧ (∑ i, a i * x i ^ 2) = 0) :
    ∃ c : Fin (m+1) → F, (∀ i, c i ≠ 0) ∧
      Nonempty ((Diag a).IsometryEquiv (addPlane (Diag c))) := by
  obtain ⟨x, hx0, hx⟩ := h
  let q := Diag a
  have hn : q.Nondegenerate := diagonal_nondegenerate a ha
  have hxq : q x = 0 := by simpa only [q, Diag, weightedSumSquares_apply, smul_eq_mul,
    _root_.sq] using hx
  have hpair : ∃ y, polar q x y ≠ 0 := by
    by_contra! hk
    exact hx0 ((nondegenerate_polar_iff.mpr hn).1 x hk)
  obtain ⟨y, hy, hxy⟩ := exists_hyperbolic_partner q x hxq hpair
  let W := (q.polarBilin x).ker ⊓ (q.polarBilin y).ker
  let qw : QuadraticForm F W := q.comp W.subtype
  obtain ⟨⟨e⟩, hqw⟩ := hyperbolic_split q x y hxq hy hxy
  have hd := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at hd
  have hdim : Module.finrank F W = m+1 := by
    change 1 + 1 + Module.finrank F W = m+3 at hd
    omega
  have hex := qw.equivalent_weightedSumSquares_units_of_nondegenerate'
    (nondegenerate_associated_iff.mpr (hqw hn)).1
  rw [hdim] at hex
  obtain ⟨c, ⟨ec⟩⟩ := hex
  refine ⟨fun i => (c i : F), fun i => (c i).ne_zero, ⟨?_⟩⟩
  exact e.symm.trans ((QuadraticMap.IsometryEquiv.prodComm (hyperbolicPlane F) qw).trans
    (ec.prod (QuadraticMap.IsometryEquiv.refl (hyperbolicPlane F))))

def SplitsOne {n : ℕ} (a : Fin (n+3) → F) (c : Fin (n+1) → F) : Prop :=
  Nonempty ((Diag a).IsometryEquiv (addPlane (Diag c)))

set_option maxHeartbeats 800000 in
theorem chart_residual [NeZero (2 : F)] (b : Fin (m+3) → F) (hb : ∀ i, b i ≠ 0)
    [Fact (∀ t : ChartFrac F m, t^2 ≠ radicand b + 0*t)] :
    ∃ c : Fin (m+1) → Chart b, (∀ i, c i ≠ 0) ∧
      SplitsOne (n := m) (fun i => algebraMap F (Chart b) (b i)) c := by
  haveI : NeZero (2 : Chart b) :=
    NeZero.nat_of_injective (n := 2) (algebraMap F (Chart b)).injective
  letI : Invertible (2 : Chart b) := invertibleOfNonzero (NeZero.ne _)
  exact split_diagonal (m := m) (a := fun i => algebraMap F (Chart b) (b i))
    (fun i => (map_ne_zero (algebraMap F (Chart b))).mpr (hb i))
    (quadric_isotropic_point_gen m b hb)

noncomputable def planeBase {V W : Type} [AddCommGroup V] [Module F V]
    {E : Type} [Field E] [Algebra F E] [Invertible (2 : F)]
    [AddCommGroup W] [Module E W] {q : QuadraticForm F V} {r : QuadraticForm E W}
    (e : (q.baseChange E).IsometryEquiv r) :
    (QuadraticForm.baseChange E (addPlane q)).IsometryEquiv (addPlane r) :=
  (baseChangeProd q (hyperbolicPlane F)).trans (e.prod baseChangeHyperbolicPlane)

end Kap15
