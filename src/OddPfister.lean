import PlaneOdd
import BinaryDescent

/-! A low-degree plane forces a four-dimensional Pfister subform over an odd extension. -/

namespace Kap15
open Subform Module

variable {F : Type} [Field F] {a : Fin 15 → F}

def ContainsFour {n : ℕ} (b : Fin n → F) : Prop :=
  ∃ (r s d : F) (w : Fin 4 → Fin n → F), r ≠ 0 ∧ s ≠ 0 ∧ d ≠ 0 ∧
    Gram b w ![r, -d*r, s, -d*s]

def OddPfister (b : Fin 15 → F) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K),
    Odd (finrank F K) ∧ ContainsFour (fun i => algebraMap F K (b i))

theorem HasTwoPlane.odd_pfister [CharZero F] (h : HasTwoPlane a) (ha : Aniso a) :
    OddPfister a := by
  obtain ⟨K,M,_,_,_,_,_,_,ho,hd,hp⟩ := h.over_odd
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) (algebraMap F K).injective
  have hk : Aniso (fun i => algebraMap F K (a i)) :=
    Curve.Springer.anisotropic_of_odd_finrank a ha ho
  exact ⟨K,inferInstance,inferInstance,inferInstance,ho,binary_descent hd hk hp⟩

#print axioms HasTwoPlane.odd_pfister
end Kap15
