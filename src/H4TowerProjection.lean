import H4TowerRational

/-! # 最後の五係数を固定した多変数射影 -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil
open Index
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

variable {F : Type} [Field F] {k : ℕ}

abbrev firstPart (b : Fin (k+5) → F) : Fin k → F :=
  fun i => b (Fin.castAdd 5 i)
abbrev lastPart (b : Fin (k+5) → F) : Fin 5 → F :=
  fun i => b (Fin.natAdd k i)

/-- Project to the first k coordinates, in the same order as the proof
    of `Index.mvPoly_pencil_induction`. -/
theorem reduce_all [CharZero F] {m : ℤ} (c : F) (b : Fin (k+5) → F)
    (hb : ∀ i, b i ≠ 0)
    (h : Clear m (diagonalValue c (firstPart b))
      (algebraMap F (Rational F k) ∘ lastPart b)) : Clear m c b := by
  induction k generalizing F with
  | zero =>
    let e := RingEquiv.ofBijective (algebraMap F (Rational F 0)) (rational_zero F)
    refine clear_change e ?_ ?_ h
    · simp [diagonalValue,e]
    · funext i
      apply congrArg (fun j => algebraMap F (Rational F 0) (b j))
      apply Fin.ext
      simp
  | succ k ih =>
    apply reduce_rat c b hb
    have hb' : ∀ i, (algebraMap F (RatFunc F) ∘ tail b) i ≠ 0 :=
      fun i => (map_ne_zero_iff _ (algebraMap F (RatFunc F)).injective).mpr (hb _)
    apply ih _ _ hb'
    let e := fracMvPolySuccEquiv k F
    refine clear_change e.symm.toRingEquiv ?_ ?_ h
    · exact e.symm_apply_eq.mpr (switch_value c (firstPart b)).symm
    · funext i
      apply e.symm_apply_eq.mpr
      simp only [Function.comp_apply,lastPart,tail,AlgEquiv.commutes]
      change algebraMap F _ (b _) = algebraMap F _ (b _)
      congr 2
      apply Fin.ext
      simp [Fin.val_natAdd]
      omega

#print axioms reduce_all
end Kap15.H4Coordinates.Cuts.Pencil
end
