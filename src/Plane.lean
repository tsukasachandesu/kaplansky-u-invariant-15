import CliffordSplit
import Corner

/-!
# Splitting hyperbolic planes off even Clifford algebras
-/

namespace Kap15
open CliffordAlgebra EquivEven QuadraticMap
open PfTenKNWittSplitting PfTenKNEvenCliffordBaseChange PfTenKNHyperbolicClifford

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

noncomputable def addPlane (q : QuadraticForm F V) := q.prod (hyperbolicPlane F)

noncomputable def swapLast (l : (V × F) ≃ₗ[F] W) {u : F} (hu : u ≠ 0) :
    ((V × (F × F)) × F) ≃ₗ[F] (W × (F × F)) where
  toFun x := (l (x.1.1, x.2), (u⁻¹ * x.1.2.1, x.1.2.2))
  invFun y := (((l.symm y.1).1, (u * y.2.1, y.2.2)), (l.symm y.1).2)
  left_inv x := by simp [← mul_assoc, hu]
  right_inv y := by simp [← mul_assoc, hu]
  map_add' x y := by simp [← map_add, mul_add]
  map_smul' a x := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    apply Prod.ext
    · exact l.map_smul a (x.1.1, x.2)
    · exact Prod.ext (mul_left_comm _ _ _) rfl

noncomputable def addPlaneIso {q : QuadraticForm F V} {r : QuadraticForm F W}
    {u : F} (hu : u ≠ 0) (e : (Q' q).IsometryEquiv (u • r)) :
    (Q' (addPlane q)).IsometryEquiv (u • addPlane r) := by
  refine ⟨swapLast e.toLinearEquiv hu, ?_⟩
  rintro ⟨⟨x, y, z⟩, t⟩
  rw [Q'_apply]
  have h := e.map_app (x,t)
  rw [Q'_apply] at h
  change u * r (e (x,t)) = q x - t * t at h
  change u * (r (e (x,t)) + (u⁻¹ * y) * z) = (q x + y * z) - t * t
  rw [mul_add, h, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hu]
  ring

variable [Invertible (2 : F)]

noncomputable def removeLine {q : QuadraticForm F V} {r : QuadraticForm F W}
    {u : F} (hu : u ≠ 0) (e : (Q' q).IsometryEquiv (u • r)) :
    even r ≃ₐ[F] CliffordAlgebra q :=
  (evenEquivOfScale r u hu).trans ((evenEquivOfIsometry e).symm.trans (equivEven q).symm)

noncomputable def planeEquiv [FiniteDimensional F V]
    {q : QuadraticForm F V} {r : QuadraticForm F W}
    {u : F} (hu : u ≠ 0) (e : (Q' q).IsometryEquiv (u • r)) :
    even (addPlane r) ≃ₐ[F] TwoMat (even r) :=
  (removeLine hu (addPlaneIso hu e)).trans ((hyperbolicPlaneEquiv q).trans
    (removeLine hu e).symm.mapMatrix)

noncomputable def threePlanes [FiniteDimensional F V]
    {q : QuadraticForm F V} {r : QuadraticForm F W}
    {u : F} (hu : u ≠ 0) (e : (Q' q).IsometryEquiv (u • r)) :
    even (addPlane (addPlane (addPlane r))) ≃ₐ[F] TwoMat (TwoMat (TwoMat (even r))) :=
  (planeEquiv hu (addPlaneIso hu (addPlaneIso hu e))).trans
    (((planeEquiv hu (addPlaneIso hu e)).trans (planeEquiv hu e).mapMatrix).mapMatrix)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean#L1894-L1921 (via LTS Wiki)
-- Credit: @xdaybreakerx
noncomputable def diagonalThreePlanes {m : ℕ} (a : Fin (m+1) → F) (ha : a 0 ≠ 0) :
    let r := QuadraticMap.weightedSumSquares F a
    even (addPlane (addPlane (addPlane r))) ≃ₐ[F] TwoMat (TwoMat (TwoMat (even r))) := by
  dsimp only
  let u := -((a 0)⁻¹)
  have hu : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
  have hu0 : u * a 0 = -1 := by rw [show u = -((a 0)⁻¹) from rfl, neg_mul, inv_mul_cancel₀ ha]
  let q := QuadraticMap.weightedSumSquares F (fun i : Fin m => u * a i.succ)
  let r := QuadraticMap.weightedSumSquares F a
  let l := (LinearEquiv.prodComm F (Fin m → F) F).trans
    (Fin.consLinearEquiv F fun _ : Fin (m+1) => F)
  have hmap (t : (Fin m → F) × F) :
      (u • r) (l t) = CliffordAlgebra.EquivEven.Q' q t := by
    rw [CliffordAlgebra.EquivEven.Q'_apply]
    have hl : l t = Fin.cons (α := fun _ : Fin (m+1) => F) t.2 t.1 := rfl
    rw [hl]
    simp only [r, q, smul_apply, QuadraticMap.weightedSumSquares_apply,
      smul_eq_mul, Fin.sum_univ_succ (n := m), Fin.cons_zero, Fin.cons_succ]
    rw [mul_add, ← mul_assoc, hu0, neg_one_mul, Finset.mul_sum]
    have hsum :
        ∑ i : Fin m, u * (a i.succ * (t.1 i * t.1 i)) =
          ∑ i : Fin m, u * a i.succ * (t.1 i * t.1 i) :=
      Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  let iso : (CliffordAlgebra.EquivEven.Q' q).IsometryEquiv (u • r) := ⟨l, hmap⟩
  exact threePlanes hu iso

end Kap15
