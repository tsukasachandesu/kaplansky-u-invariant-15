import H4Work04Chern
import H4Work05Lower

/-! # 第一 Chern 作用は射影閉包で要求する台と次元の条件を満たす -/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Work.T05.OnFiber.Projective
open H4.Work.T04
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (.of k))
  [LocallyOfFiniteType p]

include p in
theorem cover_height [IsIntegral X] {t y : X} (h : t ⋖ y) :
    (Order.height t).toNat + 1 = (Order.height y).toNat := by
  have e := (Low.height_add p t).trans (Low.height_add p y).symm
  have fin : Order.coheight y ≠ ⊤ := by
    intro top
    have q := Low.height_add p y
    rw [top,add_top,ResidueHeight.tr_point p (genericPoint X)] at q
    exact ENat.natCast_ne_top _ q.symm
  rw [Low.graded_of_finiteType p y t h,ResidueHeight.tr_point p t,
    ResidueHeight.tr_point p y,add_comm _ (1 : ℕ∞),← add_assoc] at e
  rw [ResidueHeight.tr_point p t,ResidueHeight.tr_point p y,ENat.toNat_natCast,ENat.toNat_natCast]
  exact Nat.cast_injective (R:=ℕ∞) (by
    rw [Nat.cast_add,Nat.cast_one]
    exact WithTop.add_right_cancel fin e)

variable [Infinite k] [AlgebraicGeometry.IsNoetherian X] {p}
    (qp : H4.LM.QuasiProjective p) (L : Frames X)

theorem first_divisors [IsIntegral X] : Divisors (H4.Work.T04.first L 0 qp) := by
  intro y
  rw [first_prime]
  apply Low.of_primes _ (L.frameCycle y)
  intro t ht
  have h : t ⋖ y := Classical.byContradiction fun hn => ht (L.frameAway hn)
  exact AddSubgroup.subset_closure ⟨t,h.1.le,cover_height p h,rfl⟩

#print axioms first_divisors
end H4.Work.T05.OnFiber.Projective
end
