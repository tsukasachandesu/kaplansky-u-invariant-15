import H4NonsquareFiber

/-! An explicit quadratic extension kills affine CH². This calculation
is independent of the kernel and comparison statements for projective quadrics. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts.Pencil
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [CharZero F] {n : ℕ}

def rootValue (b : Fin (n+2) → F) : F := -b (Fin.succ 0) / b 0

private theorem two_term {K : Type} [Field K] (b : Fin (n+2) → K)
    (hb : b 0 ≠ 0) (z : K) (hz : z^2 = rootValue b) : ¬ Aniso b := by
  let x := Fin.cons (α := fun _ => K) z
    (Fin.cons (α := fun _ => K) 1 (0 : Fin n → K))
  have h : (∑ i, b i * x i ^ 2) = 0 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [x,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),
      mul_zero,Finset.sum_const_zero,one_pow,mul_one,add_zero,hz,rootValue]
    field_simp
    ring
  intro ha
  have e := congrFun (ha x h) (Fin.succ 0)
  simp [x] at e

omit [CharZero F] in
theorem root_irreducible (b : Fin (n+2) → F) (hb : Aniso b) :
    Fact (∀ t : F, t^2 ≠ rootValue b + 0*t) := by
  refine ⟨fun t ht => two_term b (anisotropic_coeff_ne_zero b hb 0) t ?_ hb⟩
  simpa using ht

abbrev PairField (b : Fin (n+2) → F) := QuadraticAlgebra F (rootValue b) 0

omit [CharZero F] in
theorem isotropic_pair (b : Fin (n+2) → F) (hb : Aniso b) :
    ¬ Aniso (algebraMap F (PairField b) ∘ b) := by
  have := root_irreducible b hb
  let j := algebraMap F (PairField b)
  apply two_term (j ∘ b) ((map_ne_zero j).mpr (anisotropic_coeff_ne_zero b hb 0))
    QuadraticAlgebra.omega
  have h : (QuadraticAlgebra.omega : PairField b)^2 = j (rootValue b) := by
    simpa [sq] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap
      (a := rootValue b) (b := (0 : F)))
  exact h.trans (by simp only [rootValue,Function.comp_apply,map_div₀,map_neg])

/-- This is a calculation on the tensor product over the original base field,
including when the affine constant is zero. -/
theorem quadratic_vanishing (c : F) (b : Fin (n+7) → F) (hb : Aniso b) :
    Module.finrank F (PairField b) = 2 ∧
    AffineTwoZero (Spec (.of (PairField b ⊗[F] Model c b))) := by
  have := root_irreducible b hb
  have : CharZero (PairField b) :=
    charZero_of_injective_algebraMap (algebraMap F (PairField b)).injective
  refine ⟨QuadraticAlgebra.finrank_eq_two _ _,affineTwo_of_equiv (change c b (PairField b)).toRingEquiv ?_⟩
  apply isotropic_zero _ _ _ (isotropic_pair b hb)
  exact fun i => (map_ne_zero (algebraMap F (PairField b))).mpr (anisotropic_coeff_ne_zero b hb i)

/-- On the projective quadric use the same fixed section over the quadratic field. -/
theorem quadratic_sections (a : Fin (n+8) → F) (ha : ∀ i, a i ≠ 0) (hb : Aniso (tail a)) :
    letI := root_irreducible (tail a) hb
    let g := Spec.map (CommRingCat.ofHom (algebraMap F (PairField (tail a))))
    Spans 1 (hyperplane a g ha) ∧ Spans 2 (doubleCut a g ha) := by
  have := root_irreducible (tail a) hb
  let g := Spec.map (CommRingCat.ofHom (algebraMap F (PairField (tail a))))
  refine ⟨spans_one a g ha,isotropic_spans a g ha ?_⟩
  unfold extForm g
  rw [Spec.preimage_map]
  exact isotropic_pair (tail a) hb

open H4.Generic.Cycles H4.Generic.Cycles.Product

theorem degree_two_zero {T : Scheme.{0}} (h : AffineTwoZero T) (m : ℤ) :
    degree T m 2 = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨z,hz,rfl⟩
  refine Low.of_primes _ z fun t ht => ?_
  change reduce m (prime 0 t) = 0
  rw [h t (hz t ht), map_zero]

theorem quadratic_CH2_zero (c : F) (b : Fin (n+7) → F) (hb : Aniso b) (m : ℤ) :
    degree (Spec (.of (PairField b ⊗[F] Model c b))) m 2 = ⊥ :=
  degree_two_zero (quadratic_vanishing c b hb).2 m

#print axioms quadratic_CH2_zero
#print axioms quadratic_vanishing
#print axioms quadratic_sections
end Kap15.H4Coordinates.Cuts.Pencil
end
