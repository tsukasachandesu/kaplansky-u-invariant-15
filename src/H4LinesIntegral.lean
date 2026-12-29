/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
https://github.com/TauCetiProject/TauCeti/blob/b6b2d08d64b6f2d9b41875c56f4695859492ee98/TauCeti/LinearAlgebra/Vandermonde.lean
Lean 4.38.0-rc2 → 4.33.1. See ../Integration/LICENSE-Apache-2.0.
-/
import H4LinesComplete
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.CommRing

noncomputable section
open Matrix
theorem _root_.RingHom.map_det_vandermonde {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (v : Fin n → R) :
    f (vandermonde v).det = (vandermonde fun i ↦ f (v i)).det := by
  simp only [det_vandermonde, map_prod, map_sub]

namespace H4.Stacks433.EulerGeometry.Lines.Vieta
open MvPolynomial
abbrev Poly := MvPolynomial (Fin 6) ℤ
abbrev plug (v : Fin 6 → ℚ) := MvPolynomial.eval₂Hom (Int.castRingHom ℚ) v

/-- Vandermonde を掛けてから多項式の恒等定理を使う。整数環で約分する。 -/
theorem integral_ext {p q : Poly}
    (h : ∀ v : Fin 6 → ℚ, Function.Injective v → plug v p = plug v q) : p = q := by
  let Δ : Poly := (Matrix.vandermonde (X : Fin 6 → Poly)).det
  have nz : Δ ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr X_injective
  apply mul_left_cancel₀ nz
  apply MvPolynomial.map_injective (f:=Int.castRingHom ℚ) (by
    intro a b e
    exact_mod_cast (show (a:ℚ) = b from e))
  apply MvPolynomial.funext
  intro v
  rw [eval_map,eval_map]
  change plug v (Δ * p) = plug v (Δ * q)
  rw [map_mul,map_mul]
  by_cases hv : Function.Injective v
  · rw [h v hv]
  have e : plug v Δ = 0 := by
    unfold Δ
    rw [RingHom.map_det_vandermonde]
    simp only [plug,eval₂Hom_X']
    exact not_not.mp (fun ne => hv (Matrix.det_vandermonde_ne_zero_iff.mp ne))
  rw [e,zero_mul,zero_mul]

def completePoly (n : ℕ) : Poly :=
  PowerSeries.coeff n (∏ i : Fin 6, PowerSeries.mk (fun r => (X i : Poly) ^ r))

theorem plug_complete (v : Fin 6 → ℚ) (n : ℕ) :
    plug v (completePoly n) = complete v n := by
  have e (i : Fin 6) : PowerSeries.map (plug v) (PowerSeries.mk (fun r => (X i : Poly) ^ r)) =
      PowerSeries.mk (fun r => v i ^ r) := by
    ext r
    rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,map_pow]
    rw [plug, MvPolynomial.eval₂Hom_X']
  rw [completePoly,← PowerSeries.coeff_map,map_prod]
  simp only [e,complete,completeSeries]

def wordPoly (l : List ℕ) := (l.map (fun i => completePoly (i+1))).prod

theorem plug_word (v : Fin 6 → ℚ) (l : List ℕ) :
    plug v (wordPoly l) = (l.map (fun i => complete v (i+1))).prod := by
  simp only [wordPoly, map_list_prod, List.map_map, Function.comp_def, plug_complete]

#print axioms integral_ext
#print axioms plug_word
end H4.Stacks433.EulerGeometry.Lines.Vieta
end
