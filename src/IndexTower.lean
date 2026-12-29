import QuadSteps
import Index

/-!
# Clifford index along precisely the required finite towers

The split alternative below means a two-by-two matrix algebra over a
division algebra of degree 64. It does not mean the even Clifford algebra
splits over the base field.
-/

namespace Kap15
open KaplanskyUInvariant QuadraticMap

abbrev EvenAlg {K : Type} [CommRing K] (a : Fin 15 → K) :=
  CliffordAlgebra.even (weightedSumSquares K a)

def MatrixCase {K : Type} [CommRing K] (a : Fin 15 → K) : Prop :=
  ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra K D)
    (_ : Module.Finite K D) (_ : NoZeroDivisors D),
    Module.finrank K D = 4096 ∧ Nonempty (EvenAlg a ≃ₐ[K] Matrix (Fin 2) (Fin 2) D)

def LargeIndex {K : Type} [CommRing K] (a : Fin 15 → K) : Prop :=
  NoZeroDivisors (EvenAlg a) ∨ MatrixCase a

theorem index_step {F : Type} [Field F] [NeZero (2 : F)] (a : Fin 15 → F)
    (ha : ∀ j, a j ≠ 0) (hi : LargeIndex a) (b : Fin 16 → F) (hb : Aniso b) :
    LargeIndex (fun j => algebraMap F (Quad b) (a j)) :=
  Index.preserve_index 7 (by decide) F a ha hi b hb

theorem index_tower {F : Type} [Field F] {f : K₀ →+* F} (h : Reached F f) :
    LargeIndex (coeff f) := by
  induction h with
  | base => exact Or.inl (Seed.generic_even_division 15)
  | @extend F inst f prior b hb hn ih =>
    have := charZero_stage f
    exact index_step (coeff f) (coeff_ne f) ih b hb

theorem aniso_at_division {F : Type} [Field F] (f : K₀ →+* F)
    (hd : NoZeroDivisors (EvenAlg (coeff f))) : Aniso (coeff f) := by
  have := charZero_stage f
  exact anisotropic_of_even_domain (coeff f) (coeff_ne f) hd

theorem matrix_of_isotropic {F : Type} [Field F] {f : K₀ →+* F} (h : Reached F f)
    (hx : ¬ Aniso (coeff f)) : MatrixCase (coeff f) :=
  (index_tower h).resolve_left (fun hd => hx (aniso_at_division f hd))

theorem of_matrix_case
    (matrix_aniso : ∀ (F : Type) [Field F] [CharZero F] (f : K₀ →+* F),
      Reached F f → MatrixCase (coeff f) → Aniso (coeff f)) :
    IsUInvariant 15 := by
  apply of_reached
  intro F _ f h
  have := charZero_stage f
  exact (index_tower h).elim (aniso_at_division f) (matrix_aniso F f h)

end Kap15
