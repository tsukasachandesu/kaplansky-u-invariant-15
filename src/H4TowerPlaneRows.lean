import H4TowerPlaneClass
import H4TowerPlaneNormal

/-! # 分裂二次曲面上の極大平面と同じ座標による二重切断
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.LM.Bertini IsLocalRing
variable {n : ℕ} {L : Line X} (w : Values X) (x v : Fin n → Values X)
    (hw : L.IsSection w) (hx : ∀ j, L.IsSection (x j)) (hv : ∀ j, L.IsSection (v j))
    (quad : ∀ t : X, (∑ j, x j t * v j t) + w t ^ 2 = 0)
    (nz : ∀ t : X, (∀ j, ¬ IsUnit (v j t)) → ∃ j, IsUnit (x j t))

/-- The two rows share their first entry, the anisotropic coordinate. -/
def row (w : Values X) (v : Fin n → Values X) : Family X n := Fin.cons w v

include hw hv in
theorem row_regular : ∀ j, L.IsSection (row w v j) := by
  intro j
  cases j using Fin.cases with
  | zero => exact hw
  | succ j => simpa [row] using hv j

include quad in
theorem row_polar : Polar.form (row w x) (row w v) = 0 := by
  funext t
  simp only [Polar.form,row,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply]
  rw [add_comm,← pow_two,quad]

include quad in
theorem top_zero (t : X) (h : ∀ j, ¬ IsUnit (v j t)) : ¬ IsUnit (w t) := by
  let J := maximalIdeal (LocalRing t)
  have hw : (w t)^2 ∈ J := by
    rw [eq_neg_of_add_eq_zero_right (quad t)]
    exact J.neg_mem (J.sum_mem fun j _ => J.mul_mem_left _ ((mem_maximalIdeal _).mpr (h j)))
  exact (mem_maximalIdeal _).mp (Ideal.IsPrime.mem_of_pow_mem inferInstance 2 hw)

variable {i : Y ⟶ X} (cut : Spread.IsZeroScheme i (row w v))

include cut hw hv nz in
theorem row_spans : Spans (Homogeneous.read i (row w x)) := by
  intro y
  have h := (cut.support (row_regular w v hw hv) (i y)).mp ⟨y,rfl⟩
  obtain ⟨j,hj⟩ := nz (i y) (fun j => by simpa [row] using h j.succ)
  refine ⟨j.succ, ?_⟩
  simpa [Homogeneous.read,EulerGeometry.read,row] using hj.map (i.stalkMap y).hom

include cut hw hv quad nz in
theorem row_class [IsIntegral X] [IsIntegral Y] [AlgebraicGeometry.IsNoetherian X]
    [IsClosedImmersion i] {p : X ⟶ Spec (.of k)} [Smooth p] (q : QuasiProjective p)
    (dim : (Order.height (genericPoint X)).toNat = (Order.height (genericPoint Y)).toNat + n)
    (m : ℤ) :
    (first L q m ^ n) (prime m (genericPoint X)) =
      (2 : ℤ) • closedPush i m (prime m (genericPoint Y)) := by
  let z := i (genericPoint Y)
  have hs := row_regular w v hw hv
  have nc := (cut.support hs z).mp ⟨_,rfl⟩
  have g := nz z (fun j => by simpa [row] using nc j.succ)
  have red : Ideal.span (insert (w z) (Set.range fun j => v j z)) = RingHom.ker (i.stalkMap (genericPoint Y)).hom := by
    rw [cut.ideal hs,← Fin.range_cons]
    congr 2
    funext j
    cases j using Fin.cases <;> simp [row,z]
  have e := doubled i q v hv (d:=1) (x:=fun j => x j z) (by simpa using dim)
    red isUnit_one g (by simpa using quad z) (by
      intro t ht
      apply (cut.support hs t).mpr
      intro j
      cases j using Fin.cases with
      | zero => exact top_zero w x v quad t ht
      | succ j => simpa [row] using ht j) m
  simpa using e

#print axioms row_polar
#print axioms row_spans
#print axioms row_class
end H4.Stacks433.Plane
end
