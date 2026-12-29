/-
Adapted from OpenAI, openai/math (Apache-2.0, see LICENSE-Apache-2.0).
https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Divisors/LineBundles
Local port for H4 on Lean 4.33.1. The dependencies of the two integral surface
formulas are concatenated in import order, retaining their original namespaces. Updated conditional rewrite lemmas for 4.33.1.
-/
import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.RingTheory.Length
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Localization.Module
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.OrderOfVanishing.Basic

/- Source file: MultiplicationSequence.lean -/
/-! # Multiplication Sequence -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.MultiplicationSequence.BundleCycles

noncomputable section

section

/-!
# LineBundleCycles: the multiplication diagram for a module and a submodule

Multiplication by an equation preserves every submodule and commutes
with the actual quotient map. Its kernel and cokernel maps, and the
snake connecting map, are constructed from this diagram. They supply
the local algebra for comparing successive divisor multiplicities.
-/

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def equationEndomorphism (a : R) (N : Type*) [AddCommGroup N] [Module R N] : N →ₗ[R] N :=
  a • LinearMap.id

abbrev equationKernel (a : R) (N : Type*) [AddCommGroup N] [Module R N] :=
  (equationEndomorphism a N).ker

abbrev equationCokernel (a : R) (N : Type*) [AddCommGroup N] [Module R N] :=
  N ⧸ (equationEndomorphism a N).range

variable (a : R) (P : Submodule R M)

theorem equationEndomorphism_subtype :
    P.subtype.comp (equationEndomorphism a P) = (equationEndomorphism a M).comp P.subtype := rfl

theorem equationEndomorphism_quotient :
    P.mkQ.comp (equationEndomorphism a M) = (equationEndomorphism a (M ⧸ P)).comp P.mkQ := by
  ext x
  exact P.mkQ.map_smul a x

def equationKernelInclusion : equationKernel a P →ₗ[R] equationKernel a M :=
  LinearMap.codRestrict _ (P.subtype.comp (equationKernel a P).subtype) (fun x => by
    change a • x.1.1 = 0
    exact congrArg Subtype.val x.2)

def equationKernelQuotient : equationKernel a M →ₗ[R] equationKernel a (M ⧸ P) :=
  LinearMap.codRestrict _ (P.mkQ.comp (equationKernel a M).subtype) (fun x => by
    change a • P.mkQ x.1 = 0
    exact (P.mkQ.map_smul a x.1).symm.trans ((congrArg P.mkQ x.2).trans P.mkQ.map_zero))

theorem equationRange_subtype :
    (equationEndomorphism a P).range ≤ ((equationEndomorphism a M).range).comap P.subtype := by
  rintro x ⟨y, rfl⟩
  exact ⟨y.1, rfl⟩

theorem equationRange_quotient :
    (equationEndomorphism a M).range ≤ ((equationEndomorphism a (M ⧸ P)).range).comap P.mkQ := by
  rintro x ⟨y, rfl⟩
  exact ⟨P.mkQ y, (P.mkQ.map_smul a y).symm⟩

def equationCokernelInclusion : equationCokernel a P →ₗ[R] equationCokernel a M :=
  (equationEndomorphism a P).range.mapQ (equationEndomorphism a M).range P.subtype (equationRange_subtype a P)

def equationCokernelQuotient : equationCokernel a M →ₗ[R] equationCokernel a (M ⧸ P) :=
  (equationEndomorphism a M).range.mapQ (equationEndomorphism a (M ⧸ P)).range P.mkQ (equationRange_quotient a P)

/-- The actual connecting map of the multiplication diagram. -/
def equationSnakeBoundary : equationKernel a (M ⧸ P) →ₗ[R] equationCokernel a P :=
  SnakeLemma.δ' (equationEndomorphism a P) (equationEndomorphism a M) (equationEndomorphism a (M ⧸ P))
    P.subtype P.mkQ (LinearMap.exact_subtype_mkQ P)
    P.subtype P.mkQ (LinearMap.exact_subtype_mkQ P)
    (equationEndomorphism_subtype a P) (equationEndomorphism_quotient a P)
    (equationKernel a (M ⧸ P)).subtype (LinearMap.exact_subtype_ker_map (equationEndomorphism a (M ⧸ P)))
    (equationEndomorphism a P).range.mkQ (LinearMap.exact_map_mkQ_range (equationEndomorphism a P))
    P.mkQ_surjective P.subtype_injective

theorem equationKernelInclusion_injective : Function.Injective (equationKernelInclusion a P) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))

/-- Exactness of the kernel maps follows from actual quotient membership. -/
theorem equationKernel_exact : Function.Exact (equationKernelInclusion a P) (equationKernelQuotient a P) := by
  intro x
  constructor
  · intro hx
    have hp : x.1 ∈ P := (Submodule.Quotient.mk_eq_zero P).mp (congrArg Subtype.val hx)
    let y : equationKernel a P := ⟨⟨x.1, hp⟩, Subtype.ext x.2⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    exact (Submodule.Quotient.mk_eq_zero P).mpr y.1.2

theorem equationCokernelQuotient_surjective : Function.Surjective (equationCokernelQuotient a P) := by
  intro x
  obtain ⟨q, rfl⟩ := (equationEndomorphism a (M ⧸ P)).range.mkQ_surjective x
  obtain ⟨y, rfl⟩ := P.mkQ_surjective q
  exact ⟨(equationEndomorphism a M).range.mkQ y, rfl⟩

/-- Exactness at the kernel on the quotient, from the actual snake boundary. -/
theorem equationSnake_kernel_exact : Function.Exact (equationKernelQuotient a P) (equationSnakeBoundary a P) :=
  SnakeLemma.exact_δ'_right
    (equationEndomorphism a P) (equationEndomorphism a M) (equationEndomorphism a (M ⧸ P))
    P.subtype P.mkQ (LinearMap.exact_subtype_mkQ P)
    P.subtype P.mkQ (LinearMap.exact_subtype_mkQ P)
    (equationEndomorphism_subtype a P) (equationEndomorphism_quotient a P)
    (equationKernel a M).subtype (LinearMap.exact_subtype_ker_map (equationEndomorphism a M))
    (equationKernel a (M ⧸ P)).subtype (LinearMap.exact_subtype_ker_map (equationEndomorphism a (M ⧸ P)))
    (equationEndomorphism a P).range.mkQ (LinearMap.exact_map_mkQ_range (equationEndomorphism a P))
    P.mkQ_surjective P.subtype_injective (equationKernelQuotient a P) rfl (Submodule.subtype_injective _)

/-- Exactness at the cokernel on the submodule, from the actual snake boundary. -/
theorem equationSnake_cokernel_exact : Function.Exact (equationSnakeBoundary a P) (equationCokernelInclusion a P) :=
  SnakeLemma.exact_δ'_left
    (equationEndomorphism a P) (equationEndomorphism a M) (equationEndomorphism a (M ⧸ P))
    P.subtype P.mkQ (LinearMap.exact_subtype_mkQ P)
    P.subtype P.mkQ (LinearMap.exact_subtype_mkQ P)
    (equationEndomorphism_subtype a P) (equationEndomorphism_quotient a P)
    (equationKernel a (M ⧸ P)).subtype (LinearMap.exact_subtype_ker_map (equationEndomorphism a (M ⧸ P)))
    (equationEndomorphism a P).range.mkQ (LinearMap.exact_map_mkQ_range (equationEndomorphism a P))
    (equationEndomorphism a M).range.mkQ (LinearMap.exact_map_mkQ_range (equationEndomorphism a M))
    P.mkQ_surjective P.subtype_injective (equationCokernelInclusion a P) rfl (Submodule.mkQ_surjective _)

/-- Exactness of the two cokernel maps, using surjectivity of the original quotient. -/
theorem equationCokernel_exact : Function.Exact (equationCokernelInclusion a P) (equationCokernelQuotient a P) := by
  apply ((LinearMap.exact_subtype_mkQ P).exact_mapQ_iff
    (equationRange_subtype a P) (equationRange_quotient a P)).mpr
  rintro x ⟨_, y, hy⟩
  obtain ⟨m, hm⟩ := P.mkQ_surjective y
  refine Submodule.mem_map.mpr ⟨equationEndomorphism a M m, ⟨m, rfl⟩, ?_⟩
  exact (P.mkQ.map_smul a m).trans ((congrArg (fun q => a • q) hm).trans hy)

end

/-!
# LineBundleCycles: the symmetric kernel term for two regular equations

The actual commuting multiplication diagram has rows
R --b--> R --> R/bR. Its snake boundary identifies the kernel of a on
R/bR with the kernel of b on R/aR when both equations act injectively
on R. These are the correction terms in successive intersection lengths.
-/

variable {R : Type*} [CommRing R] (a b : R)

theorem equationEndomorphisms_commute :
    (equationEndomorphism b R).comp (equationEndomorphism a R) =
      (equationEndomorphism a R).comp (equationEndomorphism b R) := by
  apply LinearMap.ext
  intro x
  change b * (a * x) = a * (b * x)
  exact mul_left_comm b a x

/-- The connecting map in the actual commuting two-equation diagram. -/
def twoEquationBoundary (hb : Function.Injective (equationEndomorphism b R)) :
    equationKernel a (equationCokernel b R) →ₗ[R] equationCokernel a R :=
  SnakeLemma.δ' (equationEndomorphism a R) (equationEndomorphism a R)
    (equationEndomorphism a (equationCokernel b R))
    (equationEndomorphism b R) (equationEndomorphism b R).range.mkQ
      (LinearMap.exact_map_mkQ_range (equationEndomorphism b R))
    (equationEndomorphism b R) (equationEndomorphism b R).range.mkQ
      (LinearMap.exact_map_mkQ_range (equationEndomorphism b R))
    (equationEndomorphisms_commute a b)
    (equationEndomorphism_quotient a (equationEndomorphism b R).range)
    (equationKernel a (equationCokernel b R)).subtype
      (LinearMap.exact_subtype_ker_map (equationEndomorphism a (equationCokernel b R)))
    (equationEndomorphism a R).range.mkQ (LinearMap.exact_map_mkQ_range (equationEndomorphism a R))
    (Submodule.mkQ_surjective _) hb

variable (hb : Function.Injective (equationEndomorphism b R))

theorem twoEquationBoundary_kernel_exact :
    Function.Exact (equationKernelQuotient a (equationEndomorphism b R).range) (twoEquationBoundary a b hb) :=
  SnakeLemma.exact_δ'_right
    (equationEndomorphism a R) (equationEndomorphism a R) (equationEndomorphism a (equationCokernel b R))
    (equationEndomorphism b R) (equationEndomorphism b R).range.mkQ
      (LinearMap.exact_map_mkQ_range (equationEndomorphism b R))
    (equationEndomorphism b R) (equationEndomorphism b R).range.mkQ
      (LinearMap.exact_map_mkQ_range (equationEndomorphism b R))
    (equationEndomorphisms_commute a b) (equationEndomorphism_quotient a (equationEndomorphism b R).range)
    (equationKernel a R).subtype (LinearMap.exact_subtype_ker_map (equationEndomorphism a R))
    (equationKernel a (equationCokernel b R)).subtype
      (LinearMap.exact_subtype_ker_map (equationEndomorphism a (equationCokernel b R)))
    (equationEndomorphism a R).range.mkQ (LinearMap.exact_map_mkQ_range (equationEndomorphism a R))
    (Submodule.mkQ_surjective _) hb (equationKernelQuotient a (equationEndomorphism b R).range) rfl
      (Submodule.subtype_injective _)

theorem twoEquationBoundary_range_exact :
    Function.Exact (twoEquationBoundary a b hb) (equationEndomorphism b (equationCokernel a R)) :=
  SnakeLemma.exact_δ'_left
    (equationEndomorphism a R) (equationEndomorphism a R) (equationEndomorphism a (equationCokernel b R))
    (equationEndomorphism b R) (equationEndomorphism b R).range.mkQ
      (LinearMap.exact_map_mkQ_range (equationEndomorphism b R))
    (equationEndomorphism b R) (equationEndomorphism b R).range.mkQ
      (LinearMap.exact_map_mkQ_range (equationEndomorphism b R))
    (equationEndomorphisms_commute a b) (equationEndomorphism_quotient a (equationEndomorphism b R).range)
    (equationKernel a (equationCokernel b R)).subtype
      (LinearMap.exact_subtype_ker_map (equationEndomorphism a (equationCokernel b R)))
    (equationEndomorphism a R).range.mkQ (LinearMap.exact_map_mkQ_range (equationEndomorphism a R))
    (equationEndomorphism a R).range.mkQ (LinearMap.exact_map_mkQ_range (equationEndomorphism a R))
    (Submodule.mkQ_surjective _) hb (equationEndomorphism b (equationCokernel a R))
      (equationEndomorphism_quotient b (equationEndomorphism a R).range).symm (Submodule.mkQ_surjective _)

theorem twoEquationBoundary_injective (ha : Function.Injective (equationEndomorphism a R)) :
    Function.Injective (twoEquationBoundary a b hb) := by
  apply (injective_iff_map_eq_zero (twoEquationBoundary a b hb)).mpr
  intro x hx
  obtain ⟨k, hk⟩ := (twoEquationBoundary_kernel_exact a b hb x).mp hx
  have hk0 : k = 0 := Subtype.ext (ha (k.2.trans (map_zero (equationEndomorphism a R)).symm))
  exact hk.symm.trans
    ((congrArg (equationKernelQuotient a (equationEndomorphism b R).range) hk0).trans (map_zero _))

/-- The two first-kernel correction modules are actually isomorphic. -/
def twoEquationKernelEquiv (ha : Function.Injective (equationEndomorphism a R)) :
    equationKernel a (equationCokernel b R) ≃ₗ[R] equationKernel b (equationCokernel a R) := by
  let u : equationKernel a (equationCokernel b R) →ₗ[R] equationKernel b (equationCokernel a R) :=
    LinearMap.codRestrict _ (twoEquationBoundary a b hb)
      (fun x => (twoEquationBoundary_range_exact a b hb).apply_apply_eq_zero x)
  refine LinearEquiv.ofBijective u ⟨?_, ?_⟩
  · intro x y h
    exact twoEquationBoundary_injective a b hb ha (congrArg Subtype.val h)
  · intro y
    obtain ⟨x, hx⟩ := (twoEquationBoundary_range_exact a b hb y.1).mp y.2
    exact ⟨x, Subtype.ext hx⟩

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.MultiplicationSequence.BundleCycles

/- Source file: ExactSequenceLength.lean -/
/-! # Exact Sequence Length -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.ExactSequenceLength.BundleCycles

noncomputable section

/-!
# LineBundleCycles: finite-length Euler characteristic of an exact sequence

The six-term identity follows by splitting the actual sequence at its
images and applying additivity of module length. Finiteness of the four
middle terms also gives finiteness at the ends. No alternating-length
identity is supplied as an assumption.
-/

variable {R A B C D E F : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

theorem moduleLengthNat_shortExact (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (h : Function.Exact f g)
    (hB : Module.length R B ≠ ⊤) :
    (Module.length R B).toNat = (Module.length R A).toNat + (Module.length R C).toNat := by
  have hA : Module.length R A ≠ ⊤ := ne_top_of_le_ne_top hB (Module.length_le_of_injective f hf)
  have hC : Module.length R C ≠ ⊤ := ne_top_of_le_ne_top hB (Module.length_le_of_surjective g hg)
  exact (congrArg ENat.toNat (Module.length_eq_add_of_exact f g hf hg h)).trans (ENat.toNat_add hA hC)

/-- Alternating length vanishes for the actual finite six-term exact sequence. -/
theorem moduleLengthNat_sixTerm (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D)
    (i : D →ₗ[R] E) (j : E →ₗ[R] F)
    (hf : Function.Injective f) (hj : Function.Surjective j)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hhi : Function.Exact h i) (hij : Function.Exact i j)
    (hB : Module.length R B ≠ ⊤) (hC : Module.length R C ≠ ⊤)
    (hD : Module.length R D ≠ ⊤) (hE : Module.length R E ≠ ⊤) :
    ((Module.length R A).toNat : ℤ) - (Module.length R B).toNat + (Module.length R C).toNat -
      (Module.length R D).toNat + (Module.length R E).toNat - (Module.length R F).toNat = 0 := by
  have h₁ := moduleLengthNat_shortExact f.range.subtype g.rangeRestrict
    f.range.subtype_injective g.surjective_rangeRestrict hfg.linearMap_rangeRestrict hB
  have h₂ := moduleLengthNat_shortExact g.range.subtype h.rangeRestrict
    g.range.subtype_injective h.surjective_rangeRestrict hgh.linearMap_rangeRestrict hC
  have h₃ := moduleLengthNat_shortExact h.range.subtype i.rangeRestrict
    h.range.subtype_injective i.surjective_rangeRestrict hhi.linearMap_rangeRestrict hD
  have h₄ := moduleLengthNat_shortExact i.range.subtype j.rangeRestrict
    i.range.subtype_injective j.surjective_rangeRestrict hij.linearMap_rangeRestrict hE
  have hleft : (Module.length R f.range).toNat = (Module.length R A).toNat :=
    congrArg ENat.toNat (LinearEquiv.ofInjective f hf).length_eq.symm
  have hright : (Module.length R j.range).toNat = (Module.length R F).toNat := by
    rw [LinearMap.range_eq_top.mpr hj, Module.length_top]
  omega

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.ExactSequenceLength.BundleCycles

/- Source file: EquationEulerLength.lean -/
/-! # Equation Euler Length -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.EquationEulerLength.BundleCycles

noncomputable section

/-!
# LineBundleCycles: additivity of the finite multiplication Euler length

The local intersection invariant is cokernel length minus kernel length
for multiplication by the equation. Both lengths are required finite.
The actual multiplication snake sequence proves additivity across a
submodule and quotient. Modules of finite length contribute zero.
-/

variable {R : Type*} [CommRing R]

/-- Cokernel length minus kernel length, with both finiteness conditions explicit. -/
def equationEulerLength (a : R) (M : Type*) [AddCommGroup M] [Module R M]
    (_hK : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a M) ≠ ⊤)
    (_hC : Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a M) ≠ ⊤) : ℤ :=
  ((Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a M)).toNat : ℤ) - (Module.length R (MultiplicationSequence.BundleCycles.equationKernel a M)).toNat

/-- The exact snake sequence proves additivity without any injectivity assumption on multiplication. -/
theorem equationEulerLength_additive (a : R) {M : Type*} [AddCommGroup M] [Module R M]
    (P : Submodule R M)
    (hKP : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a P) ≠ ⊤)
    (hCP : Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a P) ≠ ⊤)
    (hKM : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a M) ≠ ⊤)
    (hCM : Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a M) ≠ ⊤)
    (hKQ : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a (M ⧸ P)) ≠ ⊤)
    (hCQ : Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a (M ⧸ P)) ≠ ⊤) :
    equationEulerLength a M hKM hCM =
      equationEulerLength a P hKP hCP + equationEulerLength a (M ⧸ P) hKQ hCQ := by
  have h := ExactSequenceLength.BundleCycles.moduleLengthNat_sixTerm (MultiplicationSequence.BundleCycles.equationKernelInclusion a P) (MultiplicationSequence.BundleCycles.equationKernelQuotient a P)
    (MultiplicationSequence.BundleCycles.equationSnakeBoundary a P) (MultiplicationSequence.BundleCycles.equationCokernelInclusion a P) (MultiplicationSequence.BundleCycles.equationCokernelQuotient a P)
    (MultiplicationSequence.BundleCycles.equationKernelInclusion_injective a P) (MultiplicationSequence.BundleCycles.equationCokernelQuotient_surjective a P)
    (MultiplicationSequence.BundleCycles.equationKernel_exact a P) (MultiplicationSequence.BundleCycles.equationSnake_kernel_exact a P) (MultiplicationSequence.BundleCycles.equationSnake_cokernel_exact a P)
    (MultiplicationSequence.BundleCycles.equationCokernel_exact a P) hKM hKQ hCP hCM
  unfold equationEulerLength
  omega

/-- Finite ambient length implies finite length of the multiplication kernel. -/
theorem equationKernel_length_ne_top (a : R) (M : Type*) [AddCommGroup M] [Module R M]
    (hM : Module.length R M ≠ ⊤) : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a M) ≠ ⊤ :=
  ne_top_of_le_ne_top hM (Module.length_le_of_injective (MultiplicationSequence.BundleCycles.equationKernel a M).subtype
    (Submodule.subtype_injective _))

/-- Finite ambient length implies finite length of the multiplication cokernel. -/
theorem equationCokernel_length_ne_top (a : R) (M : Type*) [AddCommGroup M] [Module R M]
    (hM : Module.length R M ≠ ⊤) : Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a M) ≠ ⊤ :=
  ne_top_of_le_ne_top hM (Module.length_le_of_surjective (MultiplicationSequence.BundleCycles.equationEndomorphism a M).range.mkQ
    (Submodule.mkQ_surjective _))

/-- A finite-length module contributes zero to the divisor intersection invariant. -/
theorem equationEulerLength_zero_of_finite (a : R) (M : Type*) [AddCommGroup M] [Module R M]
    (hK : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a M) ≠ ⊤)
    (hC : Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a M) ≠ ⊤)
    (hM : Module.length R M ≠ ⊤) : equationEulerLength a M hK hC = 0 := by
  let u := MultiplicationSequence.BundleCycles.equationEndomorphism a M
  have he : Function.Exact u.ker.subtype u.rangeRestrict := by
    intro x
    constructor
    · intro hx
      exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext y.2
  have h₁ := ExactSequenceLength.BundleCycles.moduleLengthNat_shortExact u.ker.subtype u.rangeRestrict
    u.ker.subtype_injective u.surjective_rangeRestrict he hM
  have h₂ := ExactSequenceLength.BundleCycles.moduleLengthNat_shortExact u.range.subtype u.range.mkQ
    u.range.subtype_injective u.range.mkQ_surjective (LinearMap.exact_subtype_mkQ u.range) hM
  change ((Module.length R (M ⧸ u.range)).toNat : ℤ) - (Module.length R u.ker).toNat = 0
  omega

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.EquationEulerLength.BundleCycles

/- Source file: EquationEulerEquiv.lean -/
/-! # Equation Euler Equiv -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.EquationEulerEquiv.BundleCycles

noncomputable section

/-!
# LineBundleCycles: multiplication Euler lengths under actual module isomorphisms

Linearity gives compatibility with multiplication by the equation.
The induced kernel and cokernel isomorphisms preserve their finite
lengths, allowing prime-filtration factors to use their actual R/p
presentations.
-/

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (a : R) (e : M ≃ₗ[R] N)

theorem equationKernel_map_equiv : (MultiplicationSequence.BundleCycles.equationKernel a M).map e.toLinearMap = MultiplicationSequence.BundleCycles.equationKernel a N := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change a • e x = 0
    change a • x = 0 at hx
    exact (e.map_smul a x).symm.trans ((congrArg e hx).trans e.map_zero)
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change a • e.symm y = 0
    change a • y = 0 at hy
    exact (e.symm.map_smul a y).symm.trans ((congrArg e.symm hy).trans e.symm.map_zero)

def equationKernelEquiv : MultiplicationSequence.BundleCycles.equationKernel a M ≃ₗ[R] MultiplicationSequence.BundleCycles.equationKernel a N :=
  e.ofSubmodules _ _ (equationKernel_map_equiv a e)

theorem equationRange_map_equiv :
    (MultiplicationSequence.BundleCycles.equationEndomorphism a M).range.map e.toLinearMap = (MultiplicationSequence.BundleCycles.equationEndomorphism a N).range := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, (e.map_smul a x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨a • e.symm x, ⟨e.symm x, rfl⟩, ?_⟩
    exact (e.map_smul a (e.symm x)).trans (congrArg (fun y => a • y) (e.apply_symm_apply x))

def equationCokernelEquiv : MultiplicationSequence.BundleCycles.equationCokernel a M ≃ₗ[R] MultiplicationSequence.BundleCycles.equationCokernel a N :=
  Submodule.Quotient.equiv _ _ e (equationRange_map_equiv a e)

include e

theorem equationKernel_length_equiv : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a M) = Module.length R (MultiplicationSequence.BundleCycles.equationKernel a N) :=
  (equationKernelEquiv a e).length_eq

theorem equationCokernel_length_equiv : Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a M) = Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a N) :=
  (equationCokernelEquiv a e).length_eq

theorem equationEulerLength_equiv
    (hKM : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a M) ≠ ⊤)
    (hCM : Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a M) ≠ ⊤)
    (hKN : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a N) ≠ ⊤)
    (hCN : Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a N) ≠ ⊤) :
    EquationEulerLength.BundleCycles.equationEulerLength a M hKM hCM = EquationEulerLength.BundleCycles.equationEulerLength a N hKN hCN := by
  unfold EquationEulerLength.BundleCycles.equationEulerLength
  rw [equationKernel_length_equiv a e, equationCokernel_length_equiv a e]

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.EquationEulerEquiv.BundleCycles

/- Source file: TwoEquationSymmetry.lean -/
/-! # Two Equation Symmetry -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.TwoEquationSymmetry.BundleCycles

noncomputable section

/-!
# LineBundleCycles: symmetry of successive local intersection Euler lengths

The double cokernel is the quotient by the sum of the two equation
images. Combined with the actual snake-boundary kernel isomorphism,
this proves symmetry of the finite local intersection invariant.
-/

variable {R : Type*} [CommRing R] (a b : R)

theorem equationQuotient_range :
    (MultiplicationSequence.BundleCycles.equationEndomorphism a (MultiplicationSequence.BundleCycles.equationCokernel b R)).range =
      (MultiplicationSequence.BundleCycles.equationEndomorphism a R).range.map (MultiplicationSequence.BundleCycles.equationEndomorphism b R).range.mkQ := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, hx⟩ := (MultiplicationSequence.BundleCycles.equationEndomorphism b R).range.mkQ_surjective q
    refine ⟨MultiplicationSequence.BundleCycles.equationEndomorphism a R x, ⟨x, rfl⟩, ?_⟩
    exact ((MultiplicationSequence.BundleCycles.equationEndomorphism b R).range.mkQ.map_smul a x).trans (congrArg (fun z => a • z) hx)
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(MultiplicationSequence.BundleCycles.equationEndomorphism b R).range.mkQ x, ((MultiplicationSequence.BundleCycles.equationEndomorphism b R).range.mkQ.map_smul a x).symm⟩

/-- The double cokernel is the actual quotient by the sum of the two equation images. -/
def twoEquationCokernelQuotientEquiv :
    MultiplicationSequence.BundleCycles.equationCokernel a (MultiplicationSequence.BundleCycles.equationCokernel b R) ≃ₗ[R]
      R ⧸ ((MultiplicationSequence.BundleCycles.equationEndomorphism b R).range ⊔ (MultiplicationSequence.BundleCycles.equationEndomorphism a R).range) :=
  (Submodule.quotEquivOfEq _ _ (equationQuotient_range a b)).trans
    (Submodule.quotientQuotientEquivQuotientSup (MultiplicationSequence.BundleCycles.equationEndomorphism b R).range (MultiplicationSequence.BundleCycles.equationEndomorphism a R).range)

def twoEquationCokernelEquiv :
    MultiplicationSequence.BundleCycles.equationCokernel a (MultiplicationSequence.BundleCycles.equationCokernel b R) ≃ₗ[R] MultiplicationSequence.BundleCycles.equationCokernel b (MultiplicationSequence.BundleCycles.equationCokernel a R) :=
  (twoEquationCokernelQuotientEquiv a b).trans
    ((Submodule.quotEquivOfEq _ _ (sup_comm _ _)).trans (twoEquationCokernelQuotientEquiv b a).symm)

/-- Successive intersection Euler lengths agree under interchange of the two regular equations. -/
theorem equationEulerLength_comm
    (ha : Function.Injective (MultiplicationSequence.BundleCycles.equationEndomorphism a R))
    (hb : Function.Injective (MultiplicationSequence.BundleCycles.equationEndomorphism b R))
    (hKab : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a (MultiplicationSequence.BundleCycles.equationCokernel b R)) ≠ ⊤)
    (hCab : Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a (MultiplicationSequence.BundleCycles.equationCokernel b R)) ≠ ⊤)
    (hKba : Module.length R (MultiplicationSequence.BundleCycles.equationKernel b (MultiplicationSequence.BundleCycles.equationCokernel a R)) ≠ ⊤)
    (hCba : Module.length R (MultiplicationSequence.BundleCycles.equationCokernel b (MultiplicationSequence.BundleCycles.equationCokernel a R)) ≠ ⊤) :
    EquationEulerLength.BundleCycles.equationEulerLength a (MultiplicationSequence.BundleCycles.equationCokernel b R) hKab hCab =
      EquationEulerLength.BundleCycles.equationEulerLength b (MultiplicationSequence.BundleCycles.equationCokernel a R) hKba hCba := by
  unfold EquationEulerLength.BundleCycles.equationEulerLength
  rw [(MultiplicationSequence.BundleCycles.twoEquationKernelEquiv a b hb ha).length_eq, (twoEquationCokernelEquiv a b).length_eq]

theorem equationEndomorphism_injective [IsDomain R] (ha : a ≠ 0) : Function.Injective (MultiplicationSequence.BundleCycles.equationEndomorphism a R) := by
  intro x y h
  change a * x = a * y at h
  exact mul_left_cancel₀ ha h

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.TwoEquationSymmetry.BundleCycles

/- Source file: EquationFiniteLength.lean -/
/-! # Equation Finite Length -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.EquationFiniteLength.BundleCycles

noncomputable section

/-!
# LineBundleCycles: finite local multiplication lengths for two equations

If R/(a,b) has finite length and a finite module is annihilated by b,
both the kernel and cokernel of multiplication by a have finite length.
Thus the intersection Euler length is defined from independent local
ring conditions, including in the presence of zero divisors.
-/

variable {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem moduleLength_ne_top_of_killedIdeal (I : Ideal R)
    (hI : IsFiniteLength R (R ⧸ I)) (hkill : Module.IsTorsionBySet R M I) : Module.length R M ≠ ⊤ := by
  let : Module (R ⧸ I) M := hkill.module
  let : IsScalarTower R (R ⧸ I) M := hkill.isScalarTower
  obtain ⟨_, hArt⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hI
  let : IsArtinian R (R ⧸ I) := hArt
  let : IsArtinianRing (R ⧸ I) := isArtinian_of_tower R inferInstance
  let : Module.Finite (R ⧸ I) M := Module.Finite.of_restrictScalars_finite R (R ⧸ I) M
  let : IsNoetherian (R ⧸ I) M := isNoetherian_of_tower R inferInstance
  rw [Module.length_eq_of_surjective (R := R ⧸ I) (S := R) (M := M) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

theorem moduleLength_ne_top_of_two_annihilators (a b : R)
    (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b}))
    (ha : Module.IsTorsionBy R M a) (hb : Module.IsTorsionBy R M b) : Module.length R M ≠ ⊤ := by
  apply moduleLength_ne_top_of_killedIdeal (Ideal.span {a, b}) hI
  apply (Module.isTorsionBySet_iff_is_torsion_by_span ({a, b} : Set R)).mp
  intro x r
  rcases Set.mem_insert_iff.mp r.2 with h | h
  · change r.1 • x = 0
    rw [h]
    exact @ha x
  · change r.1 • x = 0
    rw [Set.mem_singleton_iff.mp h]
    exact @hb x

theorem equationKernel_finite_of_two_equations (a b : R)
    (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b})) (hb : Module.IsTorsionBy R M b) :
    Module.length R (MultiplicationSequence.BundleCycles.equationKernel a M) ≠ ⊤ := by
  apply moduleLength_ne_top_of_two_annihilators a b hI
  · intro x
    exact Subtype.ext x.2
  · intro x
    exact Subtype.ext (@hb x.1)

theorem equationCokernel_finite_of_two_equations (a b : R)
    (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b})) (hb : Module.IsTorsionBy R M b) :
    Module.length R (MultiplicationSequence.BundleCycles.equationCokernel a M) ≠ ⊤ := by
  apply moduleLength_ne_top_of_two_annihilators a b hI
  · apply (Module.isTorsionBy_quotient_iff (MultiplicationSequence.BundleCycles.equationEndomorphism a M).range a).mpr
    intro x
    exact ⟨x, rfl⟩
  · exact hb.quotient (MultiplicationSequence.BundleCycles.equationEndomorphism a M).range

/-- The finite Euler length supplied by the actual two-equation local ring. -/
def twoEquationEulerLength (a b : R) (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b}))
    (hb : Module.IsTorsionBy R M b) : ℤ :=
  EquationEulerLength.BundleCycles.equationEulerLength a M (equationKernel_finite_of_two_equations a b hI hb)
    (equationCokernel_finite_of_two_equations a b hI hb)

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.EquationFiniteLength.BundleCycles

/- Source file: LocalIntersectionLength.lean -/
/-! # Local Intersection Length -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.LocalIntersectionLength.BundleCycles

noncomputable section

/-!
# LineBundleCycles: finite local intersection lengths for two equations

The actual double cokernel is R/(a,b), and all kernel/cokernel lengths
are finite when this quotient has finite length. For two nonzero
equations in a domain, the intersection Euler length is symmetric.
When the second multiplication on the quotient is injective, the
correction kernel vanishes and the invariant is the usual quotient length.
-/

variable {R : Type*} [CommRing R] (a b : R)

theorem equationEndomorphism_range_eq_span : (MultiplicationSequence.BundleCycles.equationEndomorphism a R).range = Ideal.span {a} :=
  Ideal.range_mul' a

def twoEquationCokernelIdealEquiv :
    MultiplicationSequence.BundleCycles.equationCokernel a (MultiplicationSequence.BundleCycles.equationCokernel b R) ≃ₗ[R] R ⧸ Ideal.span {a, b} := by
  have h : (MultiplicationSequence.BundleCycles.equationEndomorphism b R).range ⊔ (MultiplicationSequence.BundleCycles.equationEndomorphism a R).range = Ideal.span {a, b} := by
    rw [equationEndomorphism_range_eq_span, equationEndomorphism_range_eq_span, sup_comm]
    exact (Ideal.span_insert a {b}).symm
  exact (TwoEquationSymmetry.BundleCycles.twoEquationCokernelQuotientEquiv a b).trans (Submodule.quotEquivOfEq _ _ h)

theorem equationCokernel_annihilated (M : Type*) [AddCommGroup M] [Module R M] :
    Module.IsTorsionBy R (MultiplicationSequence.BundleCycles.equationCokernel a M) a := by
  apply (Module.isTorsionBy_quotient_iff (MultiplicationSequence.BundleCycles.equationEndomorphism a M).range a).mpr
  intro x
  exact ⟨x, rfl⟩

variable [IsNoetherianRing R]

/-- The finite local intersection invariant of the two actual equations. -/
def localIntersectionLength (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b})) : ℤ :=
  EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI (equationCokernel_annihilated b R)

omit [IsNoetherianRing R] in
theorem twoEquationQuotientFinite_swap (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b})) :
    IsFiniteLength R (R ⧸ Ideal.span {b, a}) :=
  (congrArg (fun I : Ideal R => IsFiniteLength R (R ⧸ I)) (Ideal.span_pair_comm (x := a) (y := b))).mp hI

/-- Symmetry follows from the two actual kernel and cokernel identifications. -/
theorem localIntersectionLength_comm [IsDomain R] (ha : a ≠ 0) (hb : b ≠ 0)
    (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b})) :
    localIntersectionLength a b hI = localIntersectionLength b a (twoEquationQuotientFinite_swap a b hI) :=
  TwoEquationSymmetry.BundleCycles.equationEulerLength_comm a b (TwoEquationSymmetry.BundleCycles.equationEndomorphism_injective a ha) (TwoEquationSymmetry.BundleCycles.equationEndomorphism_injective b hb)
    (EquationFiniteLength.BundleCycles.equationKernel_finite_of_two_equations a b hI (equationCokernel_annihilated b R))
    (EquationFiniteLength.BundleCycles.equationCokernel_finite_of_two_equations a b hI (equationCokernel_annihilated b R))
    (EquationFiniteLength.BundleCycles.equationKernel_finite_of_two_equations b a (twoEquationQuotientFinite_swap a b hI) (equationCokernel_annihilated a R))
    (EquationFiniteLength.BundleCycles.equationCokernel_finite_of_two_equations b a (twoEquationQuotientFinite_swap a b hI) (equationCokernel_annihilated a R))

/-- For a regular multiplication on R/bR, the invariant is the actual length of R/(a,b). -/
theorem localIntersectionLength_eq_quotientLength
    (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b}))
    (ha : Function.Injective (MultiplicationSequence.BundleCycles.equationEndomorphism a (MultiplicationSequence.BundleCycles.equationCokernel b R))) :
    localIntersectionLength a b hI = ((Module.length R (R ⧸ Ideal.span {a, b})).toNat : ℤ) := by
  have hK : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a (MultiplicationSequence.BundleCycles.equationCokernel b R)) = 0 := by
    change Module.length R (MultiplicationSequence.BundleCycles.equationEndomorphism a (MultiplicationSequence.BundleCycles.equationCokernel b R)).ker = 0
    rw [LinearMap.ker_eq_bot.mpr ha, Module.length_bot]
  unfold localIntersectionLength EquationFiniteLength.BundleCycles.twoEquationEulerLength EquationEulerLength.BundleCycles.equationEulerLength
  rw [hK, ENat.toNat_zero, Nat.cast_zero, sub_zero, (twoEquationCokernelIdealEquiv a b).length_eq]

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.LocalIntersectionLength.BundleCycles

/- Source file: LocalIntersectionFiniteness.lean -/
/-! # Local Intersection Finiteness -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.LocalIntersectionFiniteness.BundleCycles

noncomputable section

/-!
# LineBundleCycles: local intersection finiteness from the actual zero locus

In a Noetherian local ring an ideal with radical equal to the maximal
ideal has a finite-length quotient. Applied to the actual two-equation
ideal, this supplies the finiteness used by the symmetric intersection
invariant without assuming a multiplicity or length comparison.
-/

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

theorem finiteLength_quotient_of_radical_maximal (I : Ideal R)
    (hI : I.radical = IsLocalRing.maximalIdeal R) : IsFiniteLength R (R ⧸ I) := by
  have hmin : I.minimalPrimes = {IsLocalRing.maximalIdeal R} := by
    rw [← Ideal.radical_minimalPrimes, hI, Ideal.minimalPrimes_eq_subsingleton_self]
  have : Ring.KrullDimLE 0 (R ⧸ I) :=
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr (by
      intro J hJ
      rw [hmin, Set.mem_singleton_iff] at hJ
      subst J
      infer_instance)
  let : IsNoetherianRing (R ⧸ I) :=
    isNoetherianRing_of_surjective R (R ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsArtinianRing (R ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_quotient I, isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := I))⟩

/-- The actual local intersection number when the two-equation zero locus is the closed point. -/
def closedPointIntersectionLength (a b : R)
    (h : (Ideal.span {a, b}).radical = IsLocalRing.maximalIdeal R) : ℤ :=
  LocalIntersectionLength.BundleCycles.localIntersectionLength a b (finiteLength_quotient_of_radical_maximal (Ideal.span {a, b}) h)

theorem closedPointIntersectionLength_comm [IsDomain R] (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : (Ideal.span {a, b}).radical = IsLocalRing.maximalIdeal R)
    (hba : (Ideal.span {b, a}).radical = IsLocalRing.maximalIdeal R) :
    closedPointIntersectionLength a b hab = closedPointIntersectionLength b a hba :=
  LocalIntersectionLength.BundleCycles.localIntersectionLength_comm a b ha hb (finiteLength_quotient_of_radical_maximal (Ideal.span {a, b}) hab)

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.LocalIntersectionFiniteness.BundleCycles

/- Source file: SurfacePrimeFactors.lean -/
/-! # Surface Prime Factors -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.SurfacePrimeFactors.BundleCycles

noncomputable section

/-!
# LineBundleCycles: prime factors on a local surface

In a local domain of dimension at most two, a prime containing a nonzero
equation is either minimal over that equation or the maximal ideal.
The latter factors have finite length and contribute zero to the
multiplication Euler length.
-/

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [Ring.KrullDimLE 2 R]

theorem surfacePrime_minimal_or_maximal (b : R) (hb : b ≠ 0)
    (J : Ideal R) [J.IsPrime] (hbJ : b ∈ J) :
    J ∈ (Ideal.span {b}).minimalPrimes ∨ J = IsLocalRing.maximalIdeal R := by
  by_cases hmin : J ∈ (Ideal.span {b}).minimalPrimes
  · exact Or.inl hmin
  right
  obtain ⟨K, hK, hKJ⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {b} ≤ J from Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbJ))
  let : K.IsPrime := hK.isPrime
  have hKne : K ≠ J := fun he => hmin (he ▸ hK)
  have hKb : b ∈ K := hK.le (Ideal.subset_span (Set.mem_singleton b))
  have hKbot : K ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hKb
    exact hb hKb
  have hKheight : (1 : ℕ∞) ≤ K.height :=
    Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hKbot)
  have hJheight : (2 : ℕ∞) ≤ J.height :=
    (add_le_add hKheight (le_refl (1 : ℕ∞))).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hKJ hKne))
  have hJm : J ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top'
  apply le_antisymm hJm
  by_contra hn
  have hjlt : J < IsLocalRing.maximalIdeal R := lt_of_le_not_ge hJm hn
  have h3 : (3 : ℕ∞) ≤ (IsLocalRing.maximalIdeal R).height :=
    (add_le_add hJheight (le_refl (1 : ℕ∞))).trans (Ideal.height_add_one_le_of_lt_of_isPrime hjlt)
  have h2 : (IsLocalRing.maximalIdeal R).height ≤ (2 : ℕ∞) :=
    WithBot.coe_le_coe.mp (Ideal.height_le_ringKrullDim_of_isPrime.trans
      (Ring.krullDimLE_iff.mp ‹Ring.KrullDimLE 2 R›))
  exact (by norm_num : ¬ (3 : ℕ∞) ≤ 2) (h3.trans h2)

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.SurfacePrimeFactors.BundleCycles

/- Source file: SurfaceProperCriterion.lean -/
/-! # Surface Proper Criterion -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.SurfaceProperCriterion.BundleCycles

noncomputable section

/-!
# LineBundleCycles: proper prime-support separation gives the actual local parameter condition

If two nonunits have no common minimal prime component on a local
surface, every prime containing both is maximal. Their generated ideal
therefore has the maximal ideal as its radical, as required by the
proved local intersection formula.
-/

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

theorem surfaceProperPair_radical (a b : R) (hb : b ≠ 0) (hdim : ringKrullDim R = 2)
    (haunit : ¬ IsUnit a) (hbunit : ¬ IsUnit b)
    (hproper : ∀ P : Ideal R, P ∈ (Ideal.span {b}).minimalPrimes → a ∉ P) :
    (Ideal.span {a, b}).radical = IsLocalRing.maximalIdeal R := by
  let : Ring.KrullDimLE 2 R := Ring.krullDimLE_iff.mpr hdim.le
  have hI : Ideal.span {a, b} ≤ IsLocalRing.maximalIdeal R := by
    apply Ideal.span_le.mpr
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact haunit
    · exact (Set.mem_singleton_iff.mp ht) ▸ hbunit
  apply le_antisymm
  · exact (Ideal.radical_mono hI).trans_eq (inferInstance : (IsLocalRing.maximalIdeal R).IsPrime).radical
  · rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro P hP
    let : P.IsPrime := hP.2
    have haP : a ∈ P := hP.1 (Ideal.subset_span (Set.mem_insert a {b}))
    have hbP : b ∈ P := hP.1 (Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b)))
    rcases SurfacePrimeFactors.BundleCycles.surfacePrime_minimal_or_maximal b hb P hbP with hmin | he
    · exact False.elim (hproper P hmin haP)
    · exact he.symm.le

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.SurfaceProperCriterion.BundleCycles

/- Source file: SurfaceParameters.lean -/
/-! # Surface Parameters -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.SurfaceParameters.BundleCycles

noncomputable section

/-!
# LineBundleCycles: proper parameters on a local surface

When (a,b) has maximal radical in a two-dimensional Noetherian local
ring, a is outside every prime minimal over (b). Krull's principal
ideal theorem rules out a common minimal component. This supplies
the actual injectivity on each prime support used in intersection lengths.
-/

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

theorem surfaceParameter_not_mem_minimal (a b : R)
    (hdim : ringKrullDim R = 2)
    (hab : (Ideal.span {a, b}).radical = IsLocalRing.maximalIdeal R)
    (P : Ideal R) (hP : P ∈ (Ideal.span {b}).minimalPrimes) : a ∉ P := by
  let : P.IsPrime := hP.isPrime
  intro haP
  have hbP : b ∈ P := hP.le (Ideal.subset_span (Set.mem_singleton b))
  have hle : Ideal.span {a, b} ≤ P := by
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact haP
    · exact (Set.mem_singleton_iff.mp hx) ▸ hbP
  have hmP : IsLocalRing.maximalIdeal R ≤ P := by
    rw [← hab]
    exact (Ideal.radical_mono hle).trans_eq hP.isPrime.radical
  have hPe : P = IsLocalRing.maximalIdeal R :=
    le_antisymm (IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top') hmP
  have hh : P.height ≤ (1 : ℕ∞) :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {b}) P hP
  have hh' : ((IsLocalRing.maximalIdeal R).height : WithBot ℕ∞) ≤ 1 :=
    WithBot.coe_le_coe.mpr (hPe ▸ hh)
  rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdim] at hh'
  exact (by norm_num : ¬ (2 : WithBot ℕ∞) ≤ 1) hh'

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.SurfaceParameters.BundleCycles

/- Source file: PrimeSubquotient.lean -/
/-! # Prime Subquotient -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.PrimeSubquotient.BundleCycles

noncomputable section

/-!
# LineBundleCycles: prime cyclic subquotients of Noetherian modules

A nonzero module over a Noetherian ring contains an actual copy of R/p.
For a proper submodule N, its inverse image in M is a strictly larger
submodule whose quotient by N is this prime cyclic factor.
-/

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem exists_prime_cyclic_submodule [IsNoetherianRing R] [Nontrivial M] :
    ∃ (P : Submodule R M) (J : Ideal R), P ≠ ⊥ ∧ J.IsPrime ∧ Nonempty (P ≃ₗ[R] R ⧸ J) := by
  obtain ⟨J, hJ⟩ := associatedPrimes.nonempty R M
  obtain ⟨hp, u, hu⟩ := (isAssociatedPrime_iff_exists_injective_linearMap J M).mp hJ
  let : J.IsPrime := hp
  refine ⟨u.range, J, ?_, hp, ⟨(LinearEquiv.ofInjective u hu).symm⟩⟩
  intro hz
  have hm : u 1 ∈ u.range := ⟨1, rfl⟩
  rw [hz] at hm
  exact ((map_ne_zero_iff _ hu).mpr one_ne_zero) ((Submodule.mem_bot R).mp hm)

variable (N : Submodule R M) (P : Submodule R (M ⧸ N))

/-- Restrict the actual quotient map to the inverse image of a submodule. -/
def subquotientPreimageMap : P.comap N.mkQ →ₗ[R] P :=
  LinearMap.codRestrict P (N.mkQ.comp (P.comap N.mkQ).subtype) (fun x => x.2)

theorem subquotientPreimageMap_surjective : Function.Surjective (subquotientPreimageMap N P) := by
  intro x
  obtain ⟨m, hm⟩ := N.mkQ_surjective x.1
  refine ⟨⟨m, ?_⟩, Subtype.ext hm⟩
  exact (congrArg (fun q => q ∈ P) hm).mpr x.2

theorem subquotientPreimageMap_ker :
    (subquotientPreimageMap N P).ker = N.comap (P.comap N.mkQ).subtype := by
  ext x
  change (⟨N.mkQ x.1, x.2⟩ : P) = 0 ↔ x.1 ∈ N
  rw [Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero N

/-- The inverse-image quotient is canonically the original submodule of M/N. -/
def subquotientPreimageEquiv :
    ((P.comap N.mkQ) ⧸ N.comap (P.comap N.mkQ).subtype) ≃ₗ[R] P :=
  (Submodule.quotEquivOfEq _ _ (subquotientPreimageMap_ker N P).symm).trans
    ((subquotientPreimageMap N P).quotKerEquivOfSurjective (subquotientPreimageMap_surjective N P))

theorem subquotientPreimage_gt (hP : P ≠ ⊥) : N < P.comap N.mkQ := by
  have h := N.comapMkQOrderEmbedding.strictMono (bot_lt_iff_ne_bot.mpr hP)
  change (⊥ : Submodule R (M ⧸ N)).comap N.mkQ < P.comap N.mkQ at h
  rw [Submodule.comap_bot, Submodule.ker_mkQ] at h
  exact h

/-- Every proper submodule admits an actual strictly larger prime cyclic subquotient. -/
theorem exists_prime_cyclic_subquotient [IsNoetherianRing R] (hN : N ≠ ⊤) :
    ∃ (L : Submodule R M) (J : Ideal R), N < L ∧ J.IsPrime ∧
      Nonempty ((L ⧸ N.comap L.subtype) ≃ₗ[R] R ⧸ J) := by
  let : Nontrivial (M ⧸ N) := (Submodule.Quotient.nontrivial_iff).mpr hN
  obtain ⟨P, J, hP, hJ, ⟨e⟩⟩ := exists_prime_cyclic_submodule (R := R) (M := M ⧸ N)
  exact ⟨P.comap N.mkQ, J, subquotientPreimage_gt N P hP, hJ,
    ⟨(subquotientPreimageEquiv N P).trans e⟩⟩

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.PrimeSubquotient.BundleCycles

/- Source file: PrimeFiltration.lean -/
/-! # Prime Filtration -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.PrimeFiltration.BundleCycles

noncomputable section

/-!
# LineBundleCycles: finite prime filtrations constructed from Noetherianity

The filtration stores actual submodules, strict inclusions, prime ideals,
and isomorphisms of the successive quotients with R/p. Noetherian
induction constructs a finite such filtration above every submodule.
This supplies the finite reduction used by local intersection lengths.
-/

universe u v
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- A concrete finite sequence of prime cyclic factors from N to the full module. -/
inductive PrimeFiltrationAbove : Submodule R M → Type (max u v) where
  | top : PrimeFiltrationAbove ⊤
  | step (N L : Submodule R M) (hNL : N < L) (J : Ideal R) (hJ : J.IsPrime)
      (factor : (L ⧸ N.comap L.subtype) ≃ₗ[R] R ⧸ J)
      (tail : PrimeFiltrationAbove L) : PrimeFiltrationAbove N

namespace PrimeFiltrationAbove

def length {N : Submodule R M} : BundleCycles.PrimeFiltrationAbove N → ℕ
  | .top => 0
  | .step _ _ _ _ _ _ tail => tail.length + 1

def factors {N : Submodule R M} : BundleCycles.PrimeFiltrationAbove N → List (Ideal R)
  | .top => []
  | .step _ _ _ J _ _ tail => J :: tail.factors

theorem factors_length {N : Submodule R M} (F : BundleCycles.PrimeFiltrationAbove N) : F.factors.length = F.length := by
  induction F with
  | top => rfl
  | step N L hNL J hJ e tail ih => exact congrArg Nat.succ ih

theorem factor_isPrime {N : Submodule R M} (F : BundleCycles.PrimeFiltrationAbove N) (J : Ideal R)
    (hJ : J ∈ F.factors) : J.IsPrime := by
  induction F with
  | top => exact False.elim (List.not_mem_nil hJ)
  | step N L hNL K hK e tail ih =>
    rcases List.mem_cons.mp hJ with rfl | h
    · exact hK
    · exact ih h

end PrimeFiltrationAbove

/-- Actual prime cyclic factors and Noetherian induction provide a finite filtration. -/
theorem primeFiltrationAbove_nonempty [IsNoetherianRing R] [IsNoetherian R M] (N : Submodule R M) :
    Nonempty (BundleCycles.PrimeFiltrationAbove N) := by
  refine IsNoetherian.induction (P := fun N => Nonempty (BundleCycles.PrimeFiltrationAbove N)) ?_ N
  intro N ih
  by_cases hN : N = ⊤
  · subst N
    exact ⟨.top⟩
  · obtain ⟨L, J, hNL, hJ, ⟨e⟩⟩ := PrimeSubquotient.BundleCycles.exists_prime_cyclic_subquotient N hN
    exact ⟨.step N L hNL J hJ e (Classical.choice (ih L hNL))⟩

/-- A chosen concrete prime filtration of the whole Noetherian module. -/
def modulePrimeFiltration [IsNoetherianRing R] [IsNoetherian R M] : BundleCycles.PrimeFiltrationAbove (⊥ : Submodule R M) :=
  Classical.choice (primeFiltrationAbove_nonempty ⊥)

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.PrimeFiltration.BundleCycles

/- Source file: SubquotientImage.lean -/
/-! # Subquotient Image -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.SubquotientImage.BundleCycles

noncomputable section

/-!
# LineBundleCycles: successive factors as actual quotient submodules

The factor L/(N ∩ L) is canonically the image of L in M/N. This
identification lets the multiplication exact sequence act on each
successive factor of the constructed prime filtration.
-/

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def subquotientImageEquiv (N L : Submodule R M) :
    (L ⧸ N.comap L.subtype) ≃ₗ[R] L.map N.mkQ := by
  let g : L →ₗ[R] M ⧸ N := N.mkQ.comp L.subtype
  have hk : g.ker = N.comap L.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hr : g.range = L.map N.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans
    (g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.SubquotientImage.BundleCycles

/- Source file: LocalizedFiltrationLength.lean -/
/-! # Localized Filtration Length -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles

noncomputable section

/-!
# LineBundleCycles: local lengths from actual prime filtrations

Localization carries the actual submodule exact sequence to an exact
sequence. Its module lengths therefore add, and the length of a localized
module is the sum of the lengths of its localized prime cyclic factors.
This statement uses extended natural lengths, so no finiteness is assumed.
-/

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (S : Submonoid R)

def LocalizedFiltrationLength.BundleCycles.localizedModuleEquiv {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    LocalizedModule S M ≃ₗ[Localization S] LocalizedModule S N :=
  IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S M)
    (LocalizedModule.mkLinearMap S N) (Localization S) e

theorem LocalizedFiltrationLength.BundleCycles.localizedModuleLength_additive (P : Submodule R M) :
    Module.length (Localization S) (LocalizedModule S M) =
      Module.length (Localization S) (LocalizedModule S P) +
        Module.length (Localization S) (LocalizedModule S (M ⧸ P)) :=
  Module.length_eq_add_of_exact (LocalizedModule.map S P.subtype) (LocalizedModule.map S P.mkQ)
    (IsLocalizedModule.map_injective S _ _ P.subtype P.subtype_injective)
    (IsLocalizedModule.map_surjective S _ _ P.mkQ P.mkQ_surjective)
    (LocalizedModule.map_exact S P.subtype P.mkQ (LinearMap.exact_subtype_mkQ P))

def LocalizedFiltrationLength.BundleCycles.localizedPrimeFactorLength (J : Ideal R) : ℕ∞ :=
  Module.length (Localization S) (LocalizedModule S (R ⧸ J))

/-- All localized lengths are computed by the actual prime factors of the filtration. -/
theorem PrimeFiltration.BundleCycles.PrimeFiltrationAbove.localized_length_eq_sum {N : Submodule R M} (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove N) :
    Module.length (Localization S) (LocalizedModule S (M ⧸ N)) =
      (F.factors.map (LocalizedFiltrationLength.BundleCycles.localizedPrimeFactorLength S)).sum := by
  induction F with
  | top => exact Module.length_eq_zero
  | step N L hNL J hJ e tail ih =>
    let P := L.map N.mkQ
    have he := (LocalizedFiltrationLength.BundleCycles.localizedModuleEquiv S ((SubquotientImage.BundleCycles.subquotientImageEquiv N L).symm.trans e)).length_eq
    have hq := (LocalizedFiltrationLength.BundleCycles.localizedModuleEquiv S
      (Submodule.quotientQuotientEquivQuotient N L hNL.le)).length_eq
    change _ = LocalizedFiltrationLength.BundleCycles.localizedPrimeFactorLength S J + (tail.factors.map _).sum
    rw [LocalizedFiltrationLength.BundleCycles.localizedModuleLength_additive S P, he, hq, ih]
    rfl

end

end OAI.AlgebraicGeometry.Divisors.LineBundles

/- Source file: TwoEquationEulerFunctorial.lean -/
/-! # Two Equation Euler Functorial -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.TwoEquationEulerFunctorial.BundleCycles

noncomputable section

/-!
# LineBundleCycles: actual finite two-equation invariants on subquotients

An annihilating equation stays zero on submodules and quotients.
The proved finite-length criteria therefore apply throughout a prime
filtration. The resulting numerical invariant respects actual module
isomorphisms and the actual submodule/quotient exact sequence.
-/

variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

omit [IsNoetherianRing R] in
theorem equationAnnihilator_submodule (b : R) (hb : Module.IsTorsionBy R M b) (P : Submodule R M) :
    Module.IsTorsionBy R P b := fun {x} => Subtype.ext (@hb x.1)

variable [Module.Finite R M] (a b : R) (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b}))

theorem twoEquationEulerLength_additive (hb : Module.IsTorsionBy R M b) (P : Submodule R M) :
    EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI hb =
      EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI (equationAnnihilator_submodule b hb P) +
        EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI (hb.quotient P) :=
  EquationEulerLength.BundleCycles.equationEulerLength_additive a P
    (EquationFiniteLength.BundleCycles.equationKernel_finite_of_two_equations a b hI (equationAnnihilator_submodule b hb P))
    (EquationFiniteLength.BundleCycles.equationCokernel_finite_of_two_equations a b hI (equationAnnihilator_submodule b hb P))
    (EquationFiniteLength.BundleCycles.equationKernel_finite_of_two_equations a b hI hb)
    (EquationFiniteLength.BundleCycles.equationCokernel_finite_of_two_equations a b hI hb)
    (EquationFiniteLength.BundleCycles.equationKernel_finite_of_two_equations a b hI (hb.quotient P))
    (EquationFiniteLength.BundleCycles.equationCokernel_finite_of_two_equations a b hI (hb.quotient P))

theorem twoEquationEulerLength_equiv {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    (e : M ≃ₗ[R] N) (hbM : Module.IsTorsionBy R M b) (hbN : Module.IsTorsionBy R N b) :
    EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI hbM = EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI hbN :=
  EquationEulerEquiv.BundleCycles.equationEulerLength_equiv a e
    (EquationFiniteLength.BundleCycles.equationKernel_finite_of_two_equations a b hI hbM)
    (EquationFiniteLength.BundleCycles.equationCokernel_finite_of_two_equations a b hI hbM)
    (EquationFiniteLength.BundleCycles.equationKernel_finite_of_two_equations a b hI hbN)
    (EquationFiniteLength.BundleCycles.equationCokernel_finite_of_two_equations a b hI hbN)

theorem twoEquationEulerLength_zero_of_finite (hb : Module.IsTorsionBy R M b) (hM : Module.length R M ≠ ⊤) :
    EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI hb = 0 :=
  EquationEulerLength.BundleCycles.equationEulerLength_zero_of_finite a M
    (EquationFiniteLength.BundleCycles.equationKernel_finite_of_two_equations a b hI hb)
    (EquationFiniteLength.BundleCycles.equationCokernel_finite_of_two_equations a b hI hb) hM

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.TwoEquationEulerFunctorial.BundleCycles

/- Source file: PrimeFiltrationEuler.lean -/
/-! # Prime Filtration Euler -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles

noncomputable section

/-!
# LineBundleCycles: reduction of local intersection lengths to prime factors

The finite multiplication Euler length is the sum of the Euler lengths
of the actual prime cyclic factors of a constructed filtration. Every
factor is proved to be annihilated by the second equation, so finiteness
follows from the two-equation ideal rather than being stipulated factor
by factor.
-/

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem PrimeFiltrationEuler.BundleCycles.equationAnnihilator_equiv {N : Type*} [AddCommGroup N] [Module R N]
    (b : R) (e : M ≃ₗ[R] N) (hb : Module.IsTorsionBy R M b) :
    Module.IsTorsionBy R N b := by
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact (e.map_smul b y).symm.trans ((congrArg e (@hb y)).trans e.map_zero)

theorem PrimeFiltrationEuler.BundleCycles.primeFactor_annihilated (b : R) (hb : Module.IsTorsionBy R M b)
    (N L : Submodule R M) (J : Ideal R) (e : (L ⧸ N.comap L.subtype) ≃ₗ[R] R ⧸ J) :
    Module.IsTorsionBy R (R ⧸ J) b :=
  PrimeFiltrationEuler.BundleCycles.equationAnnihilator_equiv b e ((TwoEquationEulerFunctorial.BundleCycles.equationAnnihilator_submodule b hb L).quotient _)

variable [IsNoetherianRing R] [Module.Finite R M]
variable (a b : R) (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b}))
variable (hb : Module.IsTorsionBy R M b)

/-- Sum over the actual prime cyclic factors, with finiteness derived for each factor. -/
def PrimeFiltration.BundleCycles.PrimeFiltrationAbove.eulerSum {N : Submodule R M} : PrimeFiltration.BundleCycles.PrimeFiltrationAbove N → ℤ
  | .top => 0
  | .step N L _ J _ e tail =>
      EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI (PrimeFiltrationEuler.BundleCycles.primeFactor_annihilated b hb N L J e) +
        eulerSum tail

/-- Additivity applied to every actual successive quotient of the filtration. -/
theorem PrimeFiltration.BundleCycles.PrimeFiltrationAbove.eulerSum_eq {N : Submodule R M} (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove N) :
    F.eulerSum a b hI hb = EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI (hb.quotient N) := by
  induction F with
  | top =>
    exact (TwoEquationEulerFunctorial.BundleCycles.twoEquationEulerLength_zero_of_finite a b hI (hb.quotient ⊤)
      (by rw [Module.length_eq_zero]; exact ENat.zero_ne_top)).symm
  | step N L hNL J hJ e tail ih =>
    let P := L.map N.mkQ
    have he := TwoEquationEulerFunctorial.BundleCycles.twoEquationEulerLength_equiv a b hI
      ((SubquotientImage.BundleCycles.subquotientImageEquiv N L).symm.trans e)
      (TwoEquationEulerFunctorial.BundleCycles.equationAnnihilator_submodule b (hb.quotient N) P)
      (PrimeFiltrationEuler.BundleCycles.primeFactor_annihilated b hb N L J e)
    have hq := TwoEquationEulerFunctorial.BundleCycles.twoEquationEulerLength_equiv a b hI
      (Submodule.quotientQuotientEquivQuotient N L hNL.le)
      ((hb.quotient N).quotient P) (hb.quotient L)
    change EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI (PrimeFiltrationEuler.BundleCycles.primeFactor_annihilated b hb N L J e) +
      tail.eulerSum a b hI hb = _
    rw [ih, ← he, ← hq]
    exact (TwoEquationEulerFunctorial.BundleCycles.twoEquationEulerLength_additive a b hI (hb.quotient N) P).symm

end

end OAI.AlgebraicGeometry.Divisors.LineBundles

/- Source file: LocalizedPrimeFactor.lean -/
/-! # Localized Prime Factor -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.LocalizedPrimeFactor.BundleCycles

noncomputable section

/-!
# LineBundleCycles: lengths of localized prime cyclic factors

A cyclic factor R/J vanishes after localization at P when J is not
contained in P. The factor R/P becomes the residue field and has length
one. These are identifications of the actual localized modules.
-/

variable {R : Type*} [CommRing R]

theorem idealQuotient_annihilated (J : Ideal R) (b : R) (hb : b ∈ J) :
    Module.IsTorsionBy R (R ⧸ J) b :=
  (Module.isTorsionBy_quotient_iff J b).mpr (fun x => J.mul_mem_right x hb)

theorem annihilator_mem_ideal (J : Ideal R) (b : R)
    (hb : Module.IsTorsionBy R (R ⧸ J) b) : b ∈ J := by
  have h := (Module.isTorsionBy_quotient_iff J b).mp hb (1 : R)
  simpa only [smul_eq_mul, mul_one] using h

variable (P : Ideal R) [P.IsPrime]

theorem localizedPrimeFactorLength_zero (J : Ideal R) (hJP : ¬ J ≤ P) :
    LocalizedFiltrationLength.BundleCycles.localizedPrimeFactorLength P.primeCompl J = 0 := by
  obtain ⟨b, hbJ, hbP⟩ := SetLike.not_le_iff_exists.mp hJP
  let : Subsingleton (LocalizedModule P.primeCompl (R ⧸ J)) :=
    LocalizedModule.subsingleton_iff.mpr (fun m =>
      ⟨b, hbP, @idealQuotient_annihilated R _ J b hbJ m⟩)
  exact Module.length_eq_zero

/-- The actual localization of R/P is the residue quotient of R_P. -/
def localizedPrimeResidueEquiv :
    LocalizedModule P.primeCompl (R ⧸ P) ≃ₗ[Localization P.primeCompl]
      (Localization P.primeCompl) ⧸ IsLocalRing.maximalIdeal (Localization P.primeCompl) := by
  let A := Localization P.primeCompl
  let L := P.localized' A P.primeCompl (Algebra.linearMap R A)
  have hL : L = IsLocalRing.maximalIdeal A := by
    dsimp only [L]
    rw [Submodule.localized'_eq_span]
    exact Localization.AtPrime.map_eq_maximalIdeal
  let e : LocalizedModule P.primeCompl (R ⧸ P) ≃ₗ[R] A ⧸ L :=
    IsLocalizedModule.linearEquiv P.primeCompl (LocalizedModule.mkLinearMap _ _)
      (P.toLocalizedQuotient' A P.primeCompl (Algebra.linearMap R A))
  exact (e.extendScalarsOfIsLocalization P.primeCompl A).trans
    (Submodule.quotEquivOfEq _ _ hL)

theorem localizedPrimeFactorLength_self : LocalizedFiltrationLength.BundleCycles.localizedPrimeFactorLength P.primeCompl P = 1 := by
  let : IsSimpleModule (Localization P.primeCompl)
      ((Localization P.primeCompl) ⧸ IsLocalRing.maximalIdeal (Localization P.primeCompl)) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal _))
  unfold LocalizedFiltrationLength.BundleCycles.localizedPrimeFactorLength
  rw [(localizedPrimeResidueEquiv P).length_eq]
  exact Module.length_eq_one _ _

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.LocalizedPrimeFactor.BundleCycles

/- Source file: PrimeIntersectionLength.lean -/
/-! # Prime Intersection Length -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.PrimeIntersectionLength.BundleCycles

noncomputable section

/-!
# LineBundleCycles: prime-factor contributions are quotient lengths

On R/P, multiplication by an equation outside the prime P is injective.
Its cokernel is the actual quotient R/(P+(a)). Thus its finite Euler
contribution is exactly the local quotient length used by a divisor on
the prime support.
-/

variable {R : Type*} [CommRing R] (a : R) (J : Ideal R)

theorem quotientEquation_range :
    (MultiplicationSequence.BundleCycles.equationEndomorphism a (R ⧸ J)).range = Submodule.map J.mkQ (Ideal.span {a}) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := J.mkQ_surjective x
    exact ⟨a * r, (Ideal.span {a}).mul_mem_right r
      (Ideal.subset_span (Set.mem_singleton a)), rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, rfl⟩ := (Ideal.mem_span_singleton.mp hr)
    exact ⟨J.mkQ x, rfl⟩

def primeEquationCokernelEquiv :
    MultiplicationSequence.BundleCycles.equationCokernel a (R ⧸ J) ≃ₗ[R] R ⧸ (J ⊔ Ideal.span {a}) :=
  (Submodule.quotEquivOfEq _ _ (quotientEquation_range a J)).trans
    (Submodule.quotientQuotientEquivQuotientSup J (Ideal.span {a}))

theorem primeEquation_injective [J.IsPrime] (ha : a ∉ J) :
    Function.Injective (MultiplicationSequence.BundleCycles.equationEndomorphism a (R ⧸ J)) := by
  have hn : Ideal.Quotient.mk J a ≠ 0 := fun h => ha ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  intro x y h
  exact mul_left_cancel₀ hn h

/-- The actual quotient-length contribution on the prime support. -/
def primeIntersectionQuotientLength : ℤ :=
  ((Module.length R (R ⧸ (J ⊔ Ideal.span {a}))).toNat : ℤ)

variable [IsNoetherianRing R]

theorem twoEquationEulerLength_prime (b : R) (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b}))
    [J.IsPrime] (hb : b ∈ J) (ha : a ∉ J) :
    EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI (LocalizedPrimeFactor.BundleCycles.idealQuotient_annihilated J b hb) =
      primeIntersectionQuotientLength a J := by
  have hk : Module.length R (MultiplicationSequence.BundleCycles.equationKernel a (R ⧸ J)) = 0 := by
    change Module.length R (MultiplicationSequence.BundleCycles.equationEndomorphism a (R ⧸ J)).ker = 0
    rw [LinearMap.ker_eq_bot.mpr (primeEquation_injective a J ha), Module.length_bot]
  unfold EquationFiniteLength.BundleCycles.twoEquationEulerLength EquationEulerLength.BundleCycles.equationEulerLength primeIntersectionQuotientLength
  rw [hk, ENat.toNat_zero, Nat.cast_zero, sub_zero, (primeEquationCokernelEquiv a J).length_eq]

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.PrimeIntersectionLength.BundleCycles

/- Source file: PrimeFiltrationMultiplicity.lean -/
/-! # Prime Filtration Multiplicity -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.PrimeFiltrationMultiplicity.BundleCycles

noncomputable section

/-!
# LineBundleCycles: filtration multiplicities are actual local module lengths

Every prime cyclic factor contains each equation annihilating the module.
At a prime minimal over such an equation, all localized factors vanish
except R/P, whose length is one. The number of occurrences of P in an
actual prime filtration is therefore the length at P.
-/

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

namespace PrimeFiltrationAbove

theorem _root_.OAI.AlgebraicGeometry.Divisors.LineBundles.PrimeFiltration.BundleCycles.PrimeFiltrationAbove.factor_contains_annihilator (b : R) (hb : Module.IsTorsionBy R M b)
    {N : Submodule R M} (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove N) (J : Ideal R) (hJ : J ∈ F.factors) : b ∈ J := by
  induction F with
  | top => exact False.elim (List.not_mem_nil hJ)
  | step N L hNL K hK e tail ih =>
    rcases List.mem_cons.mp hJ with rfl | h
    · exact LocalizedPrimeFactor.BundleCycles.annihilator_mem_ideal J b (PrimeFiltrationEuler.BundleCycles.primeFactor_annihilated b hb N L J e)
    · exact ih h

end PrimeFiltrationAbove

theorem localizedPrimeFactorLength_minimal (b : R) (P : Ideal R) [P.IsPrime]
    (hP : P ∈ (Ideal.span {b}).minimalPrimes) (J : Ideal R) (hJ : J.IsPrime) (hbJ : b ∈ J) :
    LocalizedFiltrationLength.BundleCycles.localizedPrimeFactorLength P.primeCompl J = if J = P then 1 else 0 := by
  classical
  by_cases he : J = P
  · subst J
    rw [if_pos rfl]
    exact LocalizedPrimeFactor.BundleCycles.localizedPrimeFactorLength_self P
  · rw [if_neg he]
    apply LocalizedPrimeFactor.BundleCycles.localizedPrimeFactorLength_zero P J
    intro hJP
    exact he (le_antisymm hJP (hP.2 ⟨hJ, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbJ)⟩ hJP))

private theorem sum_ideal_indicators (L : List (Ideal R)) (P : Ideal R) :
    (L.map (fun J => if J = P then (1 : ℕ∞) else 0)).sum = (L.count P : ℕ∞) := by
  classical
  induction L with
  | nil => simp
  | cons J L ih =>
    by_cases h : J = P
    · subst J
      simp [ih, add_comm]
    · simp [h, ih]

namespace PrimeFiltrationAbove

/-- A prime's filtration multiplicity is the actual length after localization at that prime. -/
theorem _root_.OAI.AlgebraicGeometry.Divisors.LineBundles.PrimeFiltration.BundleCycles.PrimeFiltrationAbove.localized_length_eq_count (b : R) (hb : Module.IsTorsionBy R M b)
    (P : Ideal R) [P.IsPrime] (hP : P ∈ (Ideal.span {b}).minimalPrimes)
    {N : Submodule R M} (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove N) :
    Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl (M ⧸ N)) =
      (F.factors.count P : ℕ∞) := by
  classical
  rw [F.localized_length_eq_sum P.primeCompl]
  have hw : F.factors.map (LocalizedFiltrationLength.BundleCycles.localizedPrimeFactorLength P.primeCompl) =
      F.factors.map (fun J => if J = P then (1 : ℕ∞) else 0) := by
    apply List.map_congr_left
    intro J hJ
    exact localizedPrimeFactorLength_minimal b P hP J (F.factor_isPrime J hJ)
      (F.factor_contains_annihilator b hb J hJ)
  rw [hw]
  exact sum_ideal_indicators F.factors P

end PrimeFiltrationAbove

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.PrimeFiltrationMultiplicity.BundleCycles

/- Source file: WholeFiltration.lean -/
/-! # Whole Filtration -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles

noncomputable section

/-!
# LineBundleCycles: prime-filtration formulas on the full module

The quotient by the zero submodule is identified with the original module
by the first isomorphism theorem for its identity map. This transports
the proved filtration formulas to the full module without changing the
chosen factors.
-/

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def WholeFiltration.BundleCycles.quotientBottomEquiv : (M ⧸ (⊥ : Submodule R M)) ≃ₗ[R] M :=
  (Submodule.quotEquivOfEq _ _ LinearMap.ker_id.symm).trans
    ((LinearMap.id : M →ₗ[R] M).quotKerEquivOfSurjective Function.surjective_id)

theorem PrimeFiltration.BundleCycles.PrimeFiltrationAbove.whole_localized_length_eq_count (b : R) (hb : Module.IsTorsionBy R M b)
    (P : Ideal R) [P.IsPrime] (hP : P ∈ (Ideal.span {b}).minimalPrimes)
    (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove (⊥ : Submodule R M)) :
    Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl M) =
      (F.factors.count P : ℕ∞) :=
  (LocalizedFiltrationLength.BundleCycles.localizedModuleEquiv P.primeCompl (WholeFiltration.BundleCycles.quotientBottomEquiv (R := R) (M := M))).length_eq.symm.trans
    (F.localized_length_eq_count b hb P hP)

variable [IsNoetherianRing R] [Module.Finite R M]

theorem PrimeFiltration.BundleCycles.PrimeFiltrationAbove.whole_eulerSum_eq (a b : R) (hI : IsFiniteLength R (R ⧸ Ideal.span {a, b}))
    (hb : Module.IsTorsionBy R M b) (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove (⊥ : Submodule R M)) :
    F.eulerSum a b hI hb = EquationFiniteLength.BundleCycles.twoEquationEulerLength a b hI hb :=
  (F.eulerSum_eq a b hI hb).trans
    (TwoEquationEulerFunctorial.BundleCycles.twoEquationEulerLength_equiv a b hI WholeFiltration.BundleCycles.quotientBottomEquiv (hb.quotient ⊥) hb)

end

end OAI.AlgebraicGeometry.Divisors.LineBundles

/- Source file: SurfaceFiltrationExpansion.lean -/
/-! # Surface Filtration Expansion -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles

noncomputable section

/-!
# LineBundleCycles: local surface intersection expanded over prime supports

For proper parameters on a two-dimensional Noetherian local domain,
every prime factor contributes its actual quotient length on a minimal
prime support. All other factors are residue-field factors and have zero
Euler contribution. The resulting expansion is proved for every actual
prime filtration.
-/

variable {R : Type*} [CommRing R]

def SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight (a b : R) (P : Ideal R) : ℤ := by
  classical
  exact if P ∈ (Ideal.span {b}).minimalPrimes then PrimeIntersectionLength.BundleCycles.primeIntersectionQuotientLength a P else 0

variable [IsNoetherianRing R] [IsDomain R] [IsLocalRing R]
variable (a b : R) (hb : b ≠ 0) (hdim : ringKrullDim R = 2)
variable (hab : (Ideal.span {a, b}).radical = IsLocalRing.maximalIdeal R)

include hb hdim

theorem SurfaceFiltrationExpansion.BundleCycles.surfacePrimeEuler_eq_weight (J : Ideal R) [J.IsPrime] (hbJ : b ∈ J) :
    EquationFiniteLength.BundleCycles.twoEquationEulerLength a b (LocalIntersectionFiniteness.BundleCycles.finiteLength_quotient_of_radical_maximal _ hab)
      (LocalizedPrimeFactor.BundleCycles.idealQuotient_annihilated J b hbJ) = SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight a b J := by
  classical
  let : Ring.KrullDimLE 2 R := Ring.krullDimLE_iff.mpr hdim.le
  by_cases hJ : J ∈ (Ideal.span {b}).minimalPrimes
  · rw [SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight, if_pos hJ]
    exact PrimeIntersectionLength.BundleCycles.twoEquationEulerLength_prime a J b _ hbJ (SurfaceParameters.BundleCycles.surfaceParameter_not_mem_minimal a b hdim hab J hJ)
  · rw [SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight, if_neg hJ]
    have he := (SurfacePrimeFactors.BundleCycles.surfacePrime_minimal_or_maximal b hb J hbJ).resolve_left hJ
    apply TwoEquationEulerFunctorial.BundleCycles.twoEquationEulerLength_zero_of_finite
    apply Module.length_ne_top_iff.mpr
    apply LocalIntersectionFiniteness.BundleCycles.finiteLength_quotient_of_radical_maximal
    exact (Ideal.IsPrime.radical ‹J.IsPrime›).trans he

section

theorem PrimeFiltration.BundleCycles.PrimeFiltrationAbove.surface_eulerSum_eq {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hbM : Module.IsTorsionBy R M b) {N : Submodule R M} (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove N) :
    F.eulerSum a b (LocalIntersectionFiniteness.BundleCycles.finiteLength_quotient_of_radical_maximal _ hab) hbM =
      (F.factors.map (SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight a b)).sum := by
  induction F with
  | top => rfl
  | step N L hNL J hJ e tail ih =>
    let : J.IsPrime := hJ
    have hbJ := LocalizedPrimeFactor.BundleCycles.annihilator_mem_ideal J b (PrimeFiltrationEuler.BundleCycles.primeFactor_annihilated b hbM N L J e)
    exact congrArg₂ (· + ·) (SurfaceFiltrationExpansion.BundleCycles.surfacePrimeEuler_eq_weight a b hb hdim hab J hbJ) ih

end

/-- The actual intersection length expanded over an arbitrary prime filtration of R/bR. -/
theorem SurfaceFiltrationExpansion.BundleCycles.localIntersectionLength_eq_filtration_sum
    (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove (⊥ : Submodule R (MultiplicationSequence.BundleCycles.equationCokernel b R))) :
    LocalIntersectionLength.BundleCycles.localIntersectionLength a b (LocalIntersectionFiniteness.BundleCycles.finiteLength_quotient_of_radical_maximal _ hab) =
      (F.factors.map (SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight a b)).sum :=
  (F.whole_eulerSum_eq a b _ (LocalIntersectionLength.BundleCycles.equationCokernel_annihilated b R)).symm.trans
    (F.surface_eulerSum_eq a b hb hdim hab (LocalIntersectionLength.BundleCycles.equationCokernel_annihilated b R))

/-- Group repeated prime factors, keeping their proved occurrence multiplicities. -/
theorem SurfaceFiltrationExpansion.BundleCycles.localIntersectionLength_eq_filtration_weighted_sum
    (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove (⊥ : Submodule R (MultiplicationSequence.BundleCycles.equationCokernel b R))) :
    LocalIntersectionLength.BundleCycles.localIntersectionLength a b (LocalIntersectionFiniteness.BundleCycles.finiteLength_quotient_of_radical_maximal _ hab) =
      ∑ J ∈ F.factors.toFinset, F.factors.count J • SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight a b J :=
  (SurfaceFiltrationExpansion.BundleCycles.localIntersectionLength_eq_filtration_sum a b hb hdim hab F).trans
    (Finset.sum_list_map_count F.factors (SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight a b))

end

end OAI.AlgebraicGeometry.Divisors.LineBundles

/- Source file: LocalizedEquationLength.lean -/
/-! # Localized Equation Length -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.LocalizedEquationLength.BundleCycles

noncomputable section

/-!
# LineBundleCycles: localized equation multiplicities in actual quotient rings

The localization of R/bR is canonically R_P/bR_P. This identifies the
module length appearing in the prime-filtration formula with the actual
local quotient length defining the divisor multiplicity.
-/

variable {R : Type*} [CommRing R]

def localizedIdealQuotientEquiv (S : Submonoid R) (J : Ideal R) :
    LocalizedModule S (R ⧸ J) ≃ₗ[Localization S]
      (Localization S) ⧸ J.map (algebraMap R (Localization S)) := by
  let A := Localization S
  let L := J.localized' A S (Algebra.linearMap R A)
  have hL : L = J.map (algebraMap R A) := by
    dsimp only [L]
    rw [Submodule.localized'_eq_span]
    rfl
  let e : LocalizedModule S (R ⧸ J) ≃ₗ[R] A ⧸ L :=
    IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap _ _)
      (J.toLocalizedQuotient' A S (Algebra.linearMap R A))
  exact (e.extendScalarsOfIsLocalization S A).trans (Submodule.quotEquivOfEq _ _ hL)

def localizedEquationCokernelEquiv (S : Submonoid R) (b : R) :
    LocalizedModule S (MultiplicationSequence.BundleCycles.equationCokernel b R) ≃ₗ[Localization S]
      (Localization S) ⧸ Ideal.span {algebraMap R (Localization S) b} := by
  have h : (Ideal.span {b}).map (algebraMap R (Localization S)) =
      Ideal.span {algebraMap R (Localization S) b} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact (LocalizedFiltrationLength.BundleCycles.localizedModuleEquiv S
    (Submodule.quotEquivOfEq _ _ (LocalIntersectionLength.BundleCycles.equationEndomorphism_range_eq_span b))).trans
      ((localizedIdealQuotientEquiv S (Ideal.span {b})).trans (Submodule.quotEquivOfEq _ _ h))

/-- The actual length of the equation quotient at the specified prime. -/
def primeEquationMultiplicity (b : R) (P : Ideal R) (hP : P.IsPrime) : ℕ :=
  letI : P.IsPrime := hP
  (Module.length (Localization P.primeCompl)
    ((Localization P.primeCompl) ⧸ Ideal.span {algebraMap R (Localization P.primeCompl) b})).toNat

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.LocalizedEquationLength.BundleCycles

/- Source file: SurfaceIntersectionFormula.lean -/
/-! # Surface Intersection Formula -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.SurfaceIntersectionFormula.BundleCycles

noncomputable section

/-!
# LineBundleCycles: local surface intersection formula with actual multiplicities

The finite sum over minimal prime supports uses the actual local length
of R_P/bR_P and the actual length of R/(P+(a)). The constructed prime
filtration proves that this sum is the multiplication Euler length.
Thus the expression depends only on the equations and their local rings.
-/

variable {R : Type*} [CommRing R]

def surfaceIntersectionSummand (a b : R) (P : Ideal R) : ℤ := by
  classical
  exact if hP : P ∈ (Ideal.span {b}).minimalPrimes then
    (LocalizedEquationLength.BundleCycles.primeEquationMultiplicity b P hP.isPrime : ℤ) * PrimeIntersectionLength.BundleCycles.primeIntersectionQuotientLength a P else 0

variable [IsNoetherianRing R]

/-- The actual finite local intersection sum over the prime components of b = 0. -/
def surfaceIntersectionNumber (a b : R) : ℤ :=
  ∑ P ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {b})).toFinset,
    surfaceIntersectionSummand a b P

omit [IsNoetherianRing R] in
theorem primeEquationMultiplicity_eq_count (b : R) (P : Ideal R)
    (hP : P ∈ (Ideal.span {b}).minimalPrimes)
    (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove (⊥ : Submodule R (MultiplicationSequence.BundleCycles.equationCokernel b R))) :
    LocalizedEquationLength.BundleCycles.primeEquationMultiplicity b P hP.isPrime = F.factors.count P := by
  let : P.IsPrime := hP.isPrime
  have h := F.whole_localized_length_eq_count b (LocalIntersectionLength.BundleCycles.equationCokernel_annihilated b R) P hP
  rw [(LocalizedEquationLength.BundleCycles.localizedEquationCokernelEquiv P.primeCompl b).length_eq] at h
  have hn := congrArg ENat.toNat h
  simpa only [LocalizedEquationLength.BundleCycles.primeEquationMultiplicity, ENat.toNat_natCast] using hn

omit [IsNoetherianRing R] in
theorem surface_filtration_summand (a b : R)
    (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove (⊥ : Submodule R (MultiplicationSequence.BundleCycles.equationCokernel b R))) (P : Ideal R) :
    F.factors.count P • SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight a b P = surfaceIntersectionSummand a b P := by
  classical
  by_cases hP : P ∈ (Ideal.span {b}).minimalPrimes
  · rw [SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight, if_pos hP, surfaceIntersectionSummand, dif_pos hP,
      primeEquationMultiplicity_eq_count b P hP F, nsmul_eq_mul]
  · rw [SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight, if_neg hP, surfaceIntersectionSummand, dif_neg hP, smul_zero]

theorem surface_filtration_weighted_sum (a b : R)
    (F : PrimeFiltration.BundleCycles.PrimeFiltrationAbove (⊥ : Submodule R (MultiplicationSequence.BundleCycles.equationCokernel b R))) :
    (∑ P ∈ F.factors.toFinset, F.factors.count P • SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight a b P) =
      surfaceIntersectionNumber a b := by
  classical
  let S := (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {b})).toFinset
  let T := F.factors.toFinset ∪ S
  have hF : (∑ P ∈ F.factors.toFinset, F.factors.count P • SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight a b P) =
      ∑ P ∈ T, F.factors.count P • SurfaceFiltrationExpansion.BundleCycles.surfacePrimeIntersectionWeight a b P := by
    apply Finset.sum_subset Finset.subset_union_left
    intro P hPT hPF
    rw [List.count_eq_zero_of_not_mem (fun h => hPF (List.mem_toFinset.mpr h)), zero_smul]
  have hS : (∑ P ∈ S, surfaceIntersectionSummand a b P) =
      ∑ P ∈ T, surfaceIntersectionSummand a b P := by
    apply Finset.sum_subset Finset.subset_union_right
    intro P hPT hPS
    have hp : P ∉ (Ideal.span {b}).minimalPrimes :=
      fun h => hPS ((Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {b})).mem_toFinset.mpr h)
    rw [surfaceIntersectionSummand, dif_neg hp]
  exact hF.trans ((Finset.sum_congr rfl (fun P _ => surface_filtration_summand a b F P)).trans hS.symm)

variable [IsDomain R] [IsLocalRing R]

/-- The local intersection sum is the finite Euler length of the two actual equations. -/
theorem surfaceIntersectionNumber_eq_localIntersectionLength (a b : R) (hb : b ≠ 0)
    (hdim : ringKrullDim R = 2)
    (hab : (Ideal.span {a, b}).radical = IsLocalRing.maximalIdeal R) :
    surfaceIntersectionNumber a b =
      LocalIntersectionLength.BundleCycles.localIntersectionLength a b (LocalIntersectionFiniteness.BundleCycles.finiteLength_quotient_of_radical_maximal _ hab) := by
  let F := PrimeFiltration.BundleCycles.modulePrimeFiltration (R := R) (M := MultiplicationSequence.BundleCycles.equationCokernel b R)
  exact (surface_filtration_weighted_sum a b F).symm.trans
    (SurfaceFiltrationExpansion.BundleCycles.localIntersectionLength_eq_filtration_weighted_sum a b hb hdim hab F).symm

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.SurfaceIntersectionFormula.BundleCycles

/- Source file: SurfaceRationalOrderIntersection.lean -/
/-! # Surface Rational Order Intersection -/

namespace OAI.AlgebraicGeometry.Divisors.LineBundles.SurfaceRationalOrderIntersection.BundleCycles

noncomputable section

section

/-!
# LineBundleCycles: symmetry of the actual local surface intersection sums

The sum of local divisor multiplicity times quotient length agrees in
both orders. This follows from the proved formula and the actual snake
boundary symmetry. The multiplicities also agree definitionally with
the local ring order, and their finiteness follows from a constructed
prime filtration.
-/

variable {R : Type*} [CommRing R]

theorem primeEquationMultiplicity_eq_ord (b : R) (P : Ideal R) (hP : P.IsPrime) :
    letI : P.IsPrime := hP
    LocalizedEquationLength.BundleCycles.primeEquationMultiplicity b P hP =
      (Ring.ord (Localization P.primeCompl) (algebraMap R (Localization P.primeCompl) b)).toNat := rfl

variable [IsNoetherianRing R]

theorem primeEquation_ord_ne_top (b : R) (P : Ideal R)
    (hP : P ∈ (Ideal.span {b}).minimalPrimes) :
    letI : P.IsPrime := hP.isPrime
    Ring.ord (Localization P.primeCompl) (algebraMap R (Localization P.primeCompl) b) ≠ ⊤ := by
  let : P.IsPrime := hP.isPrime
  let F := PrimeFiltration.BundleCycles.modulePrimeFiltration (R := R) (M := MultiplicationSequence.BundleCycles.equationCokernel b R)
  have h := F.whole_localized_length_eq_count b (LocalIntersectionLength.BundleCycles.equationCokernel_annihilated b R) P hP
  rw [(LocalizedEquationLength.BundleCycles.localizedEquationCokernelEquiv P.primeCompl b).length_eq] at h
  change Module.length (Localization P.primeCompl)
    ((Localization P.primeCompl) ⧸ Ideal.span {algebraMap R (Localization P.primeCompl) b}) ≠ ⊤
  rw [h]
  exact ENat.natCast_ne_top _

variable [IsDomain R] [IsLocalRing R]

/-- The two orders of proper local divisor intersection have equal actual coefficients. -/
theorem surfaceIntersectionNumber_comm (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hdim : ringKrullDim R = 2)
    (hab : (Ideal.span {a, b}).radical = IsLocalRing.maximalIdeal R) :
    SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionNumber a b = SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionNumber b a := by
  have hba : (Ideal.span {b, a}).radical = IsLocalRing.maximalIdeal R :=
    (congrArg Ideal.radical (Ideal.span_pair_comm (x := b) (y := a))).trans hab
  exact (SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionNumber_eq_localIntersectionLength a b hb hdim hab).trans
    ((LocalIntersectionLength.BundleCycles.localIntersectionLength_comm a b ha hb _).trans
      (SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionNumber_eq_localIntersectionLength b a ha hdim hba).symm)

end

section

/-!
# LineBundleCycles: rational order as a difference of actual quotient lengths

For a one-dimensional Noetherian domain, the existing fraction-field
order of a/b equals the length of R/aR minus the length of R/bR.
This supplies the rational-function form of the local intersection
formula, with the same integer convention as Scheme.ord.
-/

variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

def fractionFieldOrder (g : K) : ℤ :=
  Multiplicative.toAdd ((Ring.ordFrac R g).unzeroD 1)

theorem fractionFieldOrder_div (a c : R) (ha : a ≠ 0) (hc : c ≠ 0) :
    fractionFieldOrder R (algebraMap R K a / algebraMap R K c) =
      ((Ring.ord R a).toNat : ℤ) - (Ring.ord R c).toNat := by
  have ha' := mem_nonZeroDivisors_iff_ne_zero.mpr ha
  have hc' := mem_nonZeroDivisors_iff_ne_zero.mpr hc
  have hA := Ring.ordMonoidWithZeroHom_eq_coe R ha'
    (ENat.natCast_toNat (Ring.ord_ne_top ha')).symm
  have hC := Ring.ordMonoidWithZeroHom_eq_coe R hc'
    (ENat.natCast_toNat (Ring.ord_ne_top hc')).symm
  unfold fractionFieldOrder
  rw [map_div₀, Ring.ordFrac_eq_ord R ha, Ring.ordFrac_eq_ord R hc, hA, hC, ← WithZero.coe_div]
  rfl

end

section

/-!
# LineBundleCycles: quotient lengths are orders on the actual prime support

The double quotient identification respects the R-algebra structure.
Restriction of scalars along R → R/P preserves module length, so the
prime-support quotient length is the ring order on R/P itself. A prime
containing a nonzero equation in a local surface has quotient dimension
at most one, as required for its rational order.
-/

variable {R : Type*} [CommRing R]

theorem primeIntersectionQuotientLength_eq_ord (a : R) (P : Ideal R) :
    PrimeIntersectionLength.BundleCycles.primeIntersectionQuotientLength a P = (Ring.ord (R ⧸ P) (Ideal.Quotient.mk P a)).toNat := by
  let J := (Ideal.span {a}).map (Ideal.Quotient.mkₐ R P)
  have hJ : J = Ideal.span {Ideal.Quotient.mk P a} := by
    dsimp only [J]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have he := (DoubleQuot.quotQuotEquivQuotSupₐ R P (Ideal.span {a})).toLinearEquiv.length_eq
  have hl := Module.length_eq_of_surjective (R := R ⧸ P) (S := R)
    (M := (R ⧸ P) ⧸ J) Ideal.Quotient.mk_surjective
  unfold PrimeIntersectionLength.BundleCycles.primeIntersectionQuotientLength Ring.ord
  rw [← he, hl, hJ]

theorem surfacePrimeSupport_krullDimLE [IsDomain R] (b : R) (hb : b ≠ 0)
    (hdim : ringKrullDim R = 2) (P : Ideal R) (hbP : b ∈ P) : Ring.KrullDimLE 1 (R ⧸ P) := by
  have h := (ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_iff_ne_zero.mpr hb) (Ideal.Quotient.eq_zero_iff_mem.mpr hbP)).trans hdim.le
  apply Ring.krullDimLE_iff.mpr
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  exact h

end

section

/-!
# LineBundleCycles: the actual rational function on a prime surface section

Reduce a and c in R/P and take their ratio in that quotient domain's
fraction field. Its order is computed by the proved quotient-length
formula whenever neither equation vanishes identically on the support.
All dimension and Noetherian instances come from the actual surface ring.
-/

variable {R : Type*} [CommRing R]

def primeSupportRationalFunction (a c : R) (P : Ideal R) [P.IsPrime] : FractionRing (R ⧸ P) :=
  algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P a) /
    algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P c)

variable [IsNoetherianRing R] [IsDomain R]

def surfacePrimeRationalOrder (a c b : R) (hb : b ≠ 0) (hdim : ringKrullDim R = 2)
    (P : Ideal R) (hP : P ∈ (Ideal.span {b}).minimalPrimes) : ℤ :=
  letI : P.IsPrime := hP.isPrime
  letI : IsNoetherianRing (R ⧸ P) :=
    isNoetherianRing_of_surjective R (R ⧸ P) (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  letI : Ring.KrullDimLE 1 (R ⧸ P) :=
    surfacePrimeSupport_krullDimLE b hb hdim P (hP.le (Ideal.subset_span (Set.mem_singleton b)))
  fractionFieldOrder (R ⧸ P) (primeSupportRationalFunction a c P)

theorem surfacePrimeRationalOrder_eq_difference (a c b : R) (hb : b ≠ 0) (hdim : ringKrullDim R = 2)
    (P : Ideal R) (hP : P ∈ (Ideal.span {b}).minimalPrimes) (ha : a ∉ P) (hc : c ∉ P) :
    surfacePrimeRationalOrder a c b hb hdim P hP =
      PrimeIntersectionLength.BundleCycles.primeIntersectionQuotientLength a P - PrimeIntersectionLength.BundleCycles.primeIntersectionQuotientLength c P := by
  let : P.IsPrime := hP.isPrime
  let : IsNoetherianRing (R ⧸ P) :=
    isNoetherianRing_of_surjective R (R ⧸ P) (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  let : Ring.KrullDimLE 1 (R ⧸ P) :=
    surfacePrimeSupport_krullDimLE b hb hdim P (hP.le (Ideal.subset_span (Set.mem_singleton b)))
  have ha' : Ideal.Quotient.mk P a ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hc' : Ideal.Quotient.mk P c ≠ 0 := fun h => hc (Ideal.Quotient.eq_zero_iff_mem.mp h)
  exact (fractionFieldOrder_div (K := FractionRing (R ⧸ P)) (R ⧸ P) _ _ ha' hc').trans
    (congrArg₂ (· - ·) (primeIntersectionQuotientLength_eq_ord a P).symm
      (primeIntersectionQuotientLength_eq_ord c P).symm)

end

section

/-!
# LineBundleCycles: rational local surface intersections with proper representatives

On each prime component of b = 0, take the actual rational function
a/c in its fraction field and its existing ring order. The weighted sum
equals I(a,b)-I(c,b), and symmetry also identifies it with I(b,a)-I(b,c).
The only restrictions are that the two numerator/denominator intersections
are proper; no equality of intersection numbers is assumed.
-/

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsDomain R]

def surfaceRationalIntersectionSummand (a c b : R) (hb : b ≠ 0) (hdim : ringKrullDim R = 2)
    (P : Ideal R) : ℤ := by
  classical
  exact if hP : P ∈ (Ideal.span {b}).minimalPrimes then
    (LocalizedEquationLength.BundleCycles.primeEquationMultiplicity b P hP.isPrime : ℤ) * surfacePrimeRationalOrder a c b hb hdim P hP else 0

def surfaceRationalIntersectionNumber (a c b : R) (hb : b ≠ 0) (hdim : ringKrullDim R = 2) : ℤ :=
  ∑ P ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {b})).toFinset,
    surfaceRationalIntersectionSummand a c b hb hdim P

variable [IsLocalRing R]
variable (a c b : R) (hb : b ≠ 0) (hdim : ringKrullDim R = 2)
variable (hab : (Ideal.span {a, b}).radical = IsLocalRing.maximalIdeal R)
variable (hcb : (Ideal.span {c, b}).radical = IsLocalRing.maximalIdeal R)

include hab hcb

theorem surfaceRationalIntersectionSummand_eq_sub (P : Ideal R) :
    surfaceRationalIntersectionSummand a c b hb hdim P =
      SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionSummand a b P - SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionSummand c b P := by
  classical
  by_cases hP : P ∈ (Ideal.span {b}).minimalPrimes
  · rw [surfaceRationalIntersectionSummand, dif_pos hP,
      SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionSummand, dif_pos hP, SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionSummand, dif_pos hP,
      surfacePrimeRationalOrder_eq_difference a c b hb hdim P hP
        (SurfaceParameters.BundleCycles.surfaceParameter_not_mem_minimal a b hdim hab P hP)
        (SurfaceParameters.BundleCycles.surfaceParameter_not_mem_minimal c b hdim hcb P hP), mul_sub]
  · rw [surfaceRationalIntersectionSummand, dif_neg hP,
      SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionSummand, dif_neg hP, SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionSummand, dif_neg hP, sub_zero]

theorem surfaceRationalIntersectionNumber_eq_sub :
    surfaceRationalIntersectionNumber a c b hb hdim =
      SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionNumber a b - SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionNumber c b := by
  unfold surfaceRationalIntersectionNumber SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionNumber
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun P _ => surfaceRationalIntersectionSummand_eq_sub a c b hb hdim hab hcb P)

/-- Local rational order on the section equals the difference of the two opposite intersections. -/
theorem surfaceRationalIntersectionNumber_eq_opposite_sub (ha : a ≠ 0) (hc : c ≠ 0) :
    surfaceRationalIntersectionNumber a c b hb hdim =
      SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionNumber b a - SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionNumber b c :=
  (surfaceRationalIntersectionNumber_eq_sub a c b hb hdim hab hcb).trans
    (congrArg₂ (· - ·) (surfaceIntersectionNumber_comm a b ha hb hdim hab)
      (surfaceIntersectionNumber_comm c b hc hb hdim hcb))

end

/-!
# LineBundleCycles: the regular local surface formula is the rational formula with denominator one

A unit denominator contributes zero quotient length. The actual rational
order on every prime support is therefore the ordinary intersection
length, without imposing a spurious proper-intersection condition on 1.
-/

variable {R : Type*} [CommRing R]

theorem primeIntersectionQuotientLength_one (P : Ideal R) :
    PrimeIntersectionLength.BundleCycles.primeIntersectionQuotientLength (1 : R) P = 0 := by
  rw [primeIntersectionQuotientLength_eq_ord, map_one, Ring.ord_one]
  rfl

variable [IsNoetherianRing R] [IsDomain R] [IsLocalRing R]

theorem surfaceRationalIntersectionSummand_one_denominator (a b : R) (hb : b ≠ 0)
    (hdim : ringKrullDim R = 2)
    (hab : (Ideal.span {a, b}).radical = IsLocalRing.maximalIdeal R) (P : Ideal R) :
    surfaceRationalIntersectionSummand a 1 b hb hdim P = SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionSummand a b P := by
  classical
  by_cases hP : P ∈ (Ideal.span {b}).minimalPrimes
  · rw [surfaceRationalIntersectionSummand, dif_pos hP,
      surfacePrimeRationalOrder_eq_difference a 1 b hb hdim P hP
        (SurfaceParameters.BundleCycles.surfaceParameter_not_mem_minimal a b hdim hab P hP)
        (fun h => hP.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)),
      primeIntersectionQuotientLength_one, sub_zero, SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionSummand, dif_pos hP]
  · rw [surfaceRationalIntersectionSummand, dif_neg hP, SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionSummand, dif_neg hP]

theorem surfaceRationalIntersectionNumber_one_denominator (a b : R) (hb : b ≠ 0)
    (hdim : ringKrullDim R = 2)
    (hab : (Ideal.span {a, b}).radical = IsLocalRing.maximalIdeal R) :
    surfaceRationalIntersectionNumber a 1 b hb hdim = SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionNumber a b := by
  unfold surfaceRationalIntersectionNumber SurfaceIntersectionFormula.BundleCycles.surfaceIntersectionNumber
  exact Finset.sum_congr rfl (fun P _ => surfaceRationalIntersectionSummand_one_denominator a b hb hdim hab P)

end

end OAI.AlgebraicGeometry.Divisors.LineBundles.SurfaceRationalOrderIntersection.BundleCycles

#print axioms OAI.AlgebraicGeometry.Divisors.LineBundles.SurfaceRationalOrderIntersection.BundleCycles.surfaceRationalIntersectionNumber_eq_opposite_sub
