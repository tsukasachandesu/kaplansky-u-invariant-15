import H4Refined
import H4LM

/-! Use the same integral cycle quotient and the same Lazard ring in both
developments. The ungraded cycle presentation supplies a module, while
the graded stage uses a ring. The module identification is explicit. -/

noncomputable section
open AlgebraicGeometry CategoryTheory TensorProduct
namespace H4.Geometry
open Generic.Cycles

structure LMInputs (O : Type) [CommRing O] [Algebra Lazard.base.Λ O] (X : Scheme.{0}) where
  k : Type
  [field : Field k]
  [zero : CharZero k]
  p : X ⟶ Spec (CommRingCat.of k)
  [sep : IsSeparated p]
  [ft : LocallyOfFiniteType p]
  [qc : QuasiCompact p]
  model : letI : Module LM.Λ O := inferInstanceAs (Module Lazard.base.Λ O)
          O ≃ₗ[LM.Λ] LM.Omega p
  resolution : LM.Resolution p
  boundary : LM.BoundaryFormula p resolution
  graph : (LM.images p).GraphInput
  bertini : (LM.system p).Bertini
  compat : (LM.divisors p).Compatibility

attribute [instance] LMInputs.field LMInputs.zero LMInputs.sep LMInputs.ft LMInputs.qc

variable {O : Type} [CommRing O] [Algebra Lazard.base.Λ O] {X : Scheme.{0}}

def LMInputs.integral (d : LMInputs O X) : (O ⊗[Lazard.base.Λ] ℤ) ≃+ CH X 0 := by
  letI : Module LM.Λ O := inferInstanceAs (Module Lazard.base.Λ O)
  exact (TensorProduct.congr d.model (LinearEquiv.refl LM.Λ ℤ)).toAddEquiv.trans
    (LM.integralComparison d.p d.resolution d.boundary d.graph d.bertini d.compat)

def LMInputs.modEight (d : LMInputs O X) :
    ((O ⊗[Lazard.base.Λ] R) ⧸ Ideal.span {(1:O) ⊗ₜ[Lazard.base.Λ] R.v}) ≃+ CH X 8 :=
  Lazard.quotientCH d.integral

variable {s : Split} {L K : Stage s} {M : Lazard.base.Graded L}

/-- The only new requirement for CompareTwo is compatibility with degree two. -/
def compareTwoOfLM (d : LMInputs M.O X)
    (graded : ∀ x : M.additiveGroup,
      x ∈ M.image2 ↔ Lazard.compare8 d.integral x ∈ degree X 8 2) : CompareTwo M :=
  ⟨X,d.integral,graded⟩

/-- For the generic restriction, it suffices to check naturality on x ⊗ 1. -/
def compareOfLM {T : Theory} (d : Diagram T L.A K.A) (ds : AddSubgroup T)
    (P : Lazard.base.Model T) (pull : P.Pull M.toModel d.tri.generic)
    (source : LMInputs P.O (total d.base d.v₀)) (target : LMInputs M.O (fiber d.base d.v₀))
    (nat : ∀ x : P.O, target.integral (pull.f x ⊗ₜ[Lazard.base.Λ] (1 : ℤ)) =
      resCH d.base d.v₀ 0 (source.integral (x ⊗ₜ[Lazard.base.Λ] (1 : ℤ))))
    (π₅ : T →+ T) (deg : ∀ x, π₅ x ∈ ds)
    (homog : ∀ x, d.tri.generic (π₅ x) = M.π 5 (d.tri.generic x)) :
    Compare M (K := K) d ds where
  product := P
  pull := pull
  eqS := source.integral
  eqT := target.integral
  π₅ := π₅
  degree := deg
  homogeneous := homog
  natural := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | tmul x n =>
      have he : x ⊗ₜ[Lazard.base.Λ] n = n • (x ⊗ₜ[Lazard.base.Λ] (1 : ℤ)) := by
        rw [← TensorProduct.tmul_smul, zsmul_eq_mul, Int.cast_id, mul_one]
      rw [he, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      exact congrArg (n • ·) (nat x)

#print axioms LMInputs.integral
#print axioms LMInputs.modEight
#print axioms compareTwoOfLM
#print axioms compareOfLM
end H4.Geometry
end
