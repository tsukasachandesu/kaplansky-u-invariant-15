import CliffordSplit

/-! Splitting and base change of quadratic forms. -/

namespace Kap15.PfTenKNWittSplitting
open QuadraticMap

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean#L483-L581 (via LTS Wiki)
-- Credit: @xdaybreakerx
/-- An isotropic vector which pairs nontrivially with another vector belongs
to a hyperbolic pair. -/
theorem exists_hyperbolic_partner {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (x : V) (hx : q x = 0)
    (h : ∃ y, polar q x y ≠ 0) :
    ∃ y, q y = 0 ∧ polar q x y = 1 := by
  obtain ⟨v, hv⟩ := h
  let z := (polar q x v)⁻¹ • v
  have hz : polar q x z = 1 := by
    simp [z, polar_smul_right, smul_eq_mul, hv]
  have hzx : polar q z x = 1 := (polar_comm q z x).trans hz
  refine ⟨z + (-q z) • x, ?_, ?_⟩
  · rw [QuadraticMap.map_add q, q.map_smul (-q z) x, hx, smul_zero, add_zero,
      polar_smul_right, hzx, smul_eq_mul, mul_one, add_neg_cancel]
  · rw [polar_add_right, hz, polar_smul_right, polar_self, hx, smul_zero, smul_zero, add_zero]

/-- The orthogonal complement of a hyperbolic pair provides an explicit split
of the full quadratic space. -/
theorem hyperbolic_split {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (x y : V) (hx : q x = 0) (hy : q y = 0)
    (hxy : polar q x y = 1) :
    let W := (q.polarBilin x).ker ⊓ (q.polarBilin y).ker
    Nonempty (((hyperbolicPlane F).prod (q.comp W.subtype)).IsometryEquiv q) ∧
      (q.Nondegenerate → (q.comp W.subtype).Nondegenerate) := by
  dsimp only
  let W := (q.polarBilin x).ker ⊓ (q.polarBilin y).ker
  let B := q.polarBilin
  have hxx : B x x = 0 := by change polar q x x = 0; rw [polar_self, hx, smul_zero]
  have hyy : B y y = 0 := by change polar q y y = 0; rw [polar_self, hy, smul_zero]
  have hxy' : B x y = 1 := hxy
  have hyx : B y x = 1 := (polar_comm q y x).trans hxy
  have hW (w : W) : B x w = 0 ∧ B y w = 0 := w.2
  let f : (F × F) × W →ₗ[F] V :=
    { toFun := fun t => t.1.1 • x + t.1.2 • y + ↑t.2
      map_add' := by
        intro a b
        change (a.1.1 + b.1.1) • x + (a.1.2 + b.1.2) • y + (↑a.2 + ↑b.2) = _
        simp only [add_smul]
        abel
      map_smul' := by
        intro a t
        change (a * t.1.1) • x + (a * t.1.2) • y + a • (↑t.2 : V) =
          a • (t.1.1 • x + t.1.2 • y + ↑t.2)
        simp [smul_add, mul_smul] }
  have Bx (t : (F × F) × W) : B x (f t) = t.1.2 := by
    change B x (t.1.1 • x + t.1.2 • y + ↑t.2) = _
    simp [map_add, map_smul, hxx, hxy', (hW t.2).1, smul_eq_mul]
  have By (t : (F × F) × W) : B y (f t) = t.1.1 := by
    change B y (t.1.1 • x + t.1.2 • y + ↑t.2) = _
    simp [map_add, map_smul, hyx, hyy, (hW t.2).2, smul_eq_mul]
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h₁ := congrArg (B y) hab
      have h₂ := congrArg (B x) hab
      rw [By, By] at h₁
      rw [Bx, Bx] at h₂
      have hu : (a.2 : V) = b.2 := by
        change a.1.1 • x + a.1.2 • y + ↑a.2 = b.1.1 • x + b.1.2 • y + ↑b.2 at hab
        rw [h₁, h₂] at hab
        exact add_left_cancel hab
      exact Prod.ext (Prod.ext h₁ h₂) (Subtype.ext hu)
    · intro v
      let w := v - (B y v • x + B x v • y)
      have hw : w ∈ W := by
        change B x w = 0 ∧ B y w = 0
        constructor <;> simp [w, map_sub, map_add, map_smul, hxx, hxy', hyx, hyy, smul_eq_mul]
      exact ⟨((B y v, B x v), ⟨w, hw⟩), by
        change B y v • x + B x v • y + (v - (B y v • x + B x v • y)) = v
        abel⟩
  constructor
  · refine ⟨{ toLinearEquiv := LinearEquiv.ofBijective f hf, map_app' := ?_ }⟩
    intro t
    change q (t.1.1 • x + t.1.2 • y + ↑t.2) = t.1.1 * t.1.2 + q ↑t.2
    have hp₁ : polar q x (t.2 : V) = 0 := (hW t.2).1
    have hp₂ : polar q y (t.2 : V) = 0 := (hW t.2).2
    simp only [QuadraticMap.map_add q, q.map_smul, hx, hy, zero_add, polar_add_left,
      polar_smul_left, polar_smul_right, hxy, hp₁, hp₂, smul_eq_mul, mul_one, mul_zero, add_zero]
    ring
  · intro hn
    have hB := nondegenerate_polar_iff.mpr hn
    apply nondegenerate_polar_iff.mp
    have hleft : LinearMap.SeparatingLeft (q.comp W.subtype).polarBilin := by
      intro w hw
      apply Subtype.ext
      apply hB.1
      intro v
      obtain ⟨t, rfl⟩ := hf.2 v
      have hwx : polar q (w : V) x = 0 := (polar_comm q _ _).trans (hW w).1
      have hwy : polar q (w : V) y = 0 := (polar_comm q _ _).trans (hW w).2
      have hwt := hw t.2
      change polar (q.comp W.subtype) w t.2 = 0 at hwt
      simp only [polar, comp_apply, map_add] at hwt
      change polar q (w : V) (t.1.1 • x + t.1.2 • y + ↑t.2) = 0
      simp only [polar_add_right, polar_smul_right, hwx, hwy, smul_zero, zero_add]
      exact hwt
    exact ⟨hleft, fun w hw => hleft w fun t => (polar_comm (q.comp W.subtype) w t).trans (hw t)⟩

end Kap15.PfTenKNWittSplitting

namespace Kap15

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean#L1497-L1575 (via LTS Wiki)
-- Credit: @xdaybreakerx
namespace PfTenKNWittBaseChange

open TensorProduct QuadraticMap PfTenKNWittSplitting
open scoped TensorProduct

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Invertible (2 : F)]

noncomputable def baseChangeIsometry {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {q : QuadraticForm F V} {r : QuadraticForm F W} (e : q.IsometryEquiv r) :
    (q.baseChange E).IsometryEquiv (r.baseChange E) where
  toLinearEquiv := e.toLinearEquiv.baseChange F E V W
  map_app' := by
    have h : (r.baseChange E).comp (e.toLinearEquiv.baseChange F E V W).toLinearMap =
        q.baseChange E := by
      apply baseChange_ext
      intro v
      simp [e.map_app]
    intro v
    exact congrArg (fun p : QuadraticForm E (E ⊗[F] V) => p v) h

noncomputable def baseChangeProd {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (q : QuadraticForm F V) (r : QuadraticForm F W) :
    (QuadraticForm.baseChange E (q.prod r)).IsometryEquiv ((q.baseChange E).prod (r.baseChange E)) where
  toLinearEquiv := TensorProduct.prodRight F E E V W
  map_app' := by
    have h : ((q.baseChange E).prod (r.baseChange E)).comp
        (TensorProduct.prodRight F E E V W).toLinearMap = QuadraticForm.baseChange E (q.prod r) := by
      apply baseChange_ext
      intro v
      simp [add_smul]
    intro v
    exact congrArg (fun p : QuadraticForm E (E ⊗[F] (V × W)) => p v) h

noncomputable def baseChangeHyperbolicPlane :
    ((hyperbolicPlane F).baseChange E).IsometryEquiv (hyperbolicPlane E) where
  toLinearEquiv := (TensorProduct.prodRight F E E F F).trans
    ((AlgebraTensorModule.rid F E E).prodCongr (AlgebraTensorModule.rid F E E))
  map_app' := by
    let e := (TensorProduct.prodRight F E E F F).trans
      ((AlgebraTensorModule.rid F E E).prodCongr (AlgebraTensorModule.rid F E E))
    have h : (hyperbolicPlane E).comp e.toLinearMap = (hyperbolicPlane F).baseChange E := by
      apply baseChange_ext
      intro v
      simp [e, Algebra.smul_def, map_mul]
    intro v
    exact congrArg (fun p : QuadraticForm E (E ⊗[F] (F × F)) => p v) h


noncomputable def baseChangeDiagonal {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → F) :
    (QuadraticForm.baseChange E (weightedSumSquares F a)).IsometryEquiv
      (weightedSumSquares E (fun i => algebraMap F E (a i))) where
  toLinearEquiv := TensorProduct.piScalarRight F E E I
  map_app' := by
    have h : (weightedSumSquares E (fun i => algebraMap F E (a i))).comp
        (TensorProduct.piScalarRight F E E I).toLinearMap = QuadraticForm.baseChange E (weightedSumSquares F a) := by
      apply baseChange_ext
      intro v
      simp [weightedSumSquares_apply, Algebra.smul_def, map_sum, map_mul,
        TensorProduct.piScalarRightHom_tmul]
    intro v
    exact congrArg (fun p : QuadraticForm E (E ⊗[F] (I → F)) => p v) h

end PfTenKNWittBaseChange

end Kap15
