import Mathlib

/-!
# An affine chart of a projective quadric as a scheme

For the principal open where a fixed linear form is nonzero, choose
the representative with that linear form equal to 1. This gives the
two-equation affine model Spec F[X_i]/(q(X), l(X)-1).
-/
noncomputable section
namespace Kap15.QuadricCycle.Chart
open MvPolynomial CategoryTheory AlgebraicGeometry
variable {F I : Type} [Field F] [Fintype I]

def eqn (a : I → F) : MvPolynomial I F := ∑ i, C (a i) * X i ^ 2

def slice (l : I → F) : MvPolynomial I F := ∑ i, C (l i) * X i

def defining (a l : I → F) : Ideal (MvPolynomial I F) :=
  Ideal.span {eqn a,slice l - 1}

abbrev RingOf (a l : I → F) := MvPolynomial I F ⧸ defining a l

def coordinate (a l : I → F) (i : I) : RingOf a l := Ideal.Quotient.mk (defining a l) (X i)

def structural (a l : I → F) : F →+* RingOf a l :=
  (Ideal.Quotient.mk (defining a l)).comp C

def affine (a l : I → F) : Scheme := Spec (CommRingCat.of (RingOf a l))

def toBase (a l : I → F) : affine a l ⟶ Spec (CommRingCat.of F) :=
  Spec.map (CommRingCat.ofHom (structural a l))

theorem chart_coordinates {A : Type} [CommRing A] (a l : I → F)
    (s : F →+* A) (x : I → A)
    (hq : (∑ i, s (a i) * (x i)^2) = 0) (hu : IsUnit (∑ i, s (l i) * x i)) :
    ∃ r : RingOf a l →+* A, (∀ i, r (coordinate a l i) * (∑ j, s (l j) * x j) = x i) ∧
      r.comp (structural a l) = s ∧
      Spec.map (CommRingCat.ofHom r) ≫ toBase a l = Spec.map (CommRingCat.ofHom s) := by
  let L := ∑ i, s (l i) * x i
  obtain ⟨u,hu'⟩ := (hu.dvd : L ∣ 1)
  let y : I → A := fun i => x i * u
  have e : (∑ i, s (a i) * (y i)^2) = 0 := by
    simp only [y,mul_pow,←mul_assoc,←Finset.sum_mul,hq,zero_mul]
  have e' : (∑ i, s (l i) * y i) = 1 := by
    simp only [y,←mul_assoc,←Finset.sum_mul]
    exact hu'.symm
  let t := eval₂Hom s y
  have h : defining a l ≤ RingHom.ker t := by
    rw [defining,Ideal.span_le]
    intro f hf
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    change t f = 0
    rcases hf with rfl|rfl
    · simpa only [t,eqn,map_sum,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X'] using e
    · simp only [t,slice,map_sub,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',map_one,e',sub_self]
  let r := Ideal.Quotient.lift (defining a l) t h
  have er : r.comp (structural a l) = s := by
    ext c
    exact eval₂Hom_C s y c
  refine ⟨r,?_,er,?_⟩
  · intro i
    have eq : r (coordinate a l i) = y i := eval₂Hom_X' s y i
    rw [eq]
    change x i * u * L = x i
    rw [mul_assoc,mul_comm u,←hu',mul_one]
  · unfold toBase
    rw [←Spec.map_comp,←er]
    rfl

theorem finite_flat {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Free A B] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A B))) ∧
      AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  constructor
  · rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  · rw [AlgebraicGeometry.Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance

end Kap15.QuadricCycle.Chart
#print axioms Kap15.QuadricCycle.Chart.chart_coordinates
#print axioms Kap15.QuadricCycle.Chart.finite_flat
