import H4SeedSymmetric
import Flags

/-!
# 塔の全段を一つの代数閉体で調べる

可算体から複素数体への埋め込みを、任意の可算拡大に延長できる。
埋め込みを全ての射について同時に選ぶ必要はない。
-/
noncomputable section
open Cardinal Kap15 H4.Generic.Cycles.Diagonal
namespace H4.CommonField

variable {F E : Type} [Field F] [Field E]

/-- 超越基底を先に写し、残りの代数拡大だけに代数閉性を使う。 -/
theorem extend [Countable F] [Countable E] (f : F →+* E) (a : F →+* ℂ) :
    ∃ σ : E →+* ℂ, σ.comp f = a := by
  let := f.toAlgebra
  let := a.toAlgebra
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis F ℂ
  have ht' : #ℂ = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht mk_le_aleph0 (by rw [mk_complex]; exact aleph0_lt_continuum)
  obtain ⟨i⟩ := (le_def s t).mp (by
    rw [← ht',mk_complex]
    exact mk_le_aleph0.trans aleph0_lt_continuum.le)
  let K := IntermediateField.adjoin F (Set.range (@Subtype.val E s))
  let e : K →ₐ[F] ℂ :=
    (IntermediateField.adjoin F _).val.comp
      (hs.1.aevalEquivField.symm.trans (ht.1.comp i i.injective).aevalEquivField).toAlgHom
  let := e.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K E := hs.isAlgebraic_field
  let g : E →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨g.toRingHom, ?_⟩
  ext x
  exact (g.commutes (algebraMap F K x)).trans (e.commutes x)

theorem countableRat (ι : Type) [Countable ι] (L : Type) [Field L] [Countable L] :
    Countable (FractionRing (MvPolynomial ι L)) := by
  let R := MvPolynomial ι L
  have : Countable R := mk_le_aleph0_iff.mp (MvPolynomial.cardinalMk_le_max.trans
    (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  exact countable_fractionRing R

theorem countableBase : Countable K₀ := countableRat (Fin 15) ℚ

theorem countableStage {f : K₀ →+* F} (h : Reached F f) : Countable F := by
  induction h with
  | base => exact countableBase
  | @extend F inst f prior b hb hn ih =>
    have : Countable (Rat14 F) := countableRat (Fin 14) F
    exact countable_quadraticAlgebra _ _ _

theorem countablePath {g : F →+* E} {ds : List ℕ} (h : ChartPath F E g ds) :
    Countable F → Countable E := by
  induction h with
  | nil => exact fun h => h
  | @cons K L _ _ m b hb hn p ds rest ih =>
    intro hf
    have : Countable (ChartFrac K m) := countableRat (Fin (m+1)) K
    exact ih (countable_quadraticAlgebra _ _ _)

theorem generic : Nonempty (Symmetric.F →+* ℂ) := by
  have := countableBase
  have : Countable Symmetric.F := countableRat Symmetric.Off K₀
  obtain ⟨τ,_⟩ := extend (algebraMap ℚ Symmetric.F) (algebraMap ℚ ℂ)
  exact ⟨τ⟩

#print axioms extend
#print axioms countableStage
#print axioms generic
end H4.CommonField
end
