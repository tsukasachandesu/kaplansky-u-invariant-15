import H4TowerCayleyLast
import OrthogonalChart

/-! # 直交補の一つの係数と判別式
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag
open Kap15.H4Coordinates.Cuts
namespace H4.Tower.Eight
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E : Type} [Field F] [Field E] {A B : Type} [CommRing A] [CommRing B]

open Kap15 Kap15.Subform
variable {n : ℕ} {a : Fin n → F} {b : Fin (n+1) → F}

/-- 九本を直交補の非零ベクトル一つで補い、その係数を先頭に置く。 -/
theorem complete_one [NeZero (2 : F)] (ha : ∀ i, a i ≠ 0)
    (hb : Aniso b) (e : (Diag a).Isometry (Diag b)) (hd : IsSquare (-(∏ i, b i))) :
    ∃ w : Fin (n+1) → F, Aniso w ∧ Fin.tail w = a ∧ IsSquare (-(∏ i, w i)) ∧
      Nonempty ((Diag w).IsometryEquiv (Diag b)) := by
  let u : Fin n → Fin (n+1) → F := fun i => e (Pi.single i 1)
  obtain ⟨v,hv,hv'⟩ := further_vector b u (Nat.lt_succ_self n)
  let w : Fin (n+1) → F := Fin.cons (Q b v) a
  let U : Fin (n+1) → Fin (n+1) → F := Fin.cons v u
  have hg : Gram b U w := (Cayley.gram e).cons v rfl (fun i => by rw [Bsym]; exact hv' i)
  have hw (i) : w i ≠ 0 := by
    cases i using Fin.cases with
    | zero => exact fun h => hv (hb v h)
    | succ i => exact ha i
  have hin := hg.combine_injective hw
  let j := LinearEquiv.ofBijective (Subform.combine U) ⟨hin,LinearMap.surjective_of_injective hin⟩
  let iso : (Diag w).IsometryEquiv (Diag b) := by
    refine ⟨j,fun x => ?_⟩
    change Diag b (Subform.combine U x) = _
    rw [diag_Q,diag_Q,hg.combine_Q]
  refine ⟨w,?_,?_,?_,⟨iso⟩⟩
  · intro x hx
    apply hin
    rw [map_zero]
    exact hb _ ((hg.combine_Q x).trans hx)
  · exact Fin.tail_cons _ _
  · rw [← hg.determinant,← mul_neg]
    rw [_root_.sq]
    exact (IsSquare.mul_self _).mul hd

#print axioms complete_one
end H4.Tower.Eight
end
