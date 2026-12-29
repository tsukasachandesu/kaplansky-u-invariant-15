import H4FlagCycles
import Mathlib.RingTheory.Polynomial.Quotient

/-! 開集合の Spec 上で交点のサイクルを計算する。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Product.Moving
open H4.LM.BaseChange
namespace H4.Orthogonal.BigCell
open Transverse MvPolynomial
set_option maxHeartbeats 950000
variable (m : ℕ) (k : Type) [Field k]

abbrev affine : Scheme.{0} := Spec (CommRingCat.of (Ring m k))

theorem prime_variables (σ : Type) (A : Type) [CommRing A] [IsDomain A] :
    (idealOfVars σ A).IsPrime := by
  rw [vars_ker]
  exact RingHom.ker_isPrime _

theorem pointIdeal_prime : (pointIdeal m k).IsPrime := by
  let I := idealOfVars (Normal m) k
  have h : I.IsPrime := prime_variables _ _
  let e := quotientEquivQuotientMvPolynomial (σ := Along m) I
  exact (Ideal.Quotient.isDomain_iff_prime _).mp
    (Function.Injective.isDomain e.symm e.symm.injective)

/-- 入射条件、補完条件、それらの交点の一般点。 -/
def incidencePt : affine m k :=
  (⟨pointIdeal m k,pointIdeal_prime m k⟩ : PrimeSpectrum (Ring m k))

def schubertPt : affine m k :=
  (⟨oppositeIdeal m k,prime_variables _ _⟩ : PrimeSpectrum (Ring m k))

def originPt : affine m k :=
  (⟨RingHom.ker (origin (Normal m) (Along m) k),RingHom.ker_isPrime _⟩ : PrimeSpectrum (Ring m k))

theorem meet_support :
    closure ({incidencePt m k} : Set (affine m k)) ∩ closure {schubertPt m k} =
      closure {originPt m k} := by
  change closure ({⟨pointIdeal m k,_⟩} : Set (PrimeSpectrum (Ring m k))) ∩
    closure {⟨oppositeIdeal m k,_⟩} = closure {⟨RingHom.ker (origin (Normal m) (Along m) k),_⟩}
  rw [PrimeSpectrum.closure_singleton,PrimeSpectrum.closure_singleton,
    PrimeSpectrum.closure_singleton,← PrimeSpectrum.zeroLocus_sup]
  exact congrArg (fun I : Ideal (Ring m k) => PrimeSpectrum.zeroLocus (I : Set (Ring m k)))
    (sum_eq _ _ _)

theorem origin_closed : IsClosed ({originPt m k} : Set (affine m k)) := by
  change IsClosed ({⟨RingHom.ker (origin (Normal m) (Along m) k),_⟩} : Set (PrimeSpectrum (Ring m k)))
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (RingHom.ker_isMaximal_of_surjective _ (onto _ _ _))

/-- 補正項を含む Serre 交点数を係数にした交点サイクル。 -/
theorem cycle_intersection (N : ℕ) :
    euler (pointIdeal m k) (oppositeIdeal m k) N •
      productCycle (𝟙 (affine m k)) (𝟙 (affine m k))
        (Finsupp.single (incidencePt m k) 1) (Finsupp.single (schubertPt m k) 1) =
      Finsupp.single (originPt m k) 1 := by
  rw [(intersection m k).2.2 N, one_smul, product_single,one_mul,one_smul]
  apply Flag.components_of_generic
  exact (meet_support m k).symm

theorem class_intersection (N : ℕ) (c : ℤ) :
    cl c (euler (pointIdeal m k) (oppositeIdeal m k) N •
      productCycle (𝟙 (affine m k)) (𝟙 (affine m k))
        (Finsupp.single (incidencePt m k) 1) (Finsupp.single (schubertPt m k) 1)) =
      prime c (originPt m k) := by
  rw [cycle_intersection]
  rfl
end H4.Orthogonal.BigCell
#print axioms H4.Orthogonal.BigCell.origin_closed
#print axioms H4.Orthogonal.BigCell.class_intersection
end
