import Mathlib

/-! Isometries, scaling, and splitting one hyperbolic plane. -/

namespace Kap15

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean#L472-L481 (via LTS Wiki)
-- Credit: @xdaybreakerx
namespace PfTenKNWittSplitting

open QuadraticMap

def hyperbolicPlane (F : Type*) [Field F] : QuadraticForm F (F × F) :=
  linMulLin (LinearMap.fst F F F) (LinearMap.snd F F F)

@[simp]
theorem hyperbolicPlane_apply {F : Type*} [Field F] (x : F × F) :
    hyperbolicPlane F x = x.1 * x.2 := rfl
end PfTenKNWittSplitting

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean#L1649-L1782 (via LTS Wiki)
-- Credit: @xdaybreakerx
namespace PfTenKNEvenCliffordBaseChange

open CliffordAlgebra TensorProduct
open scoped TensorProduct

variable {F V : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]

private theorem eq_of_add_self_eq_add_self {K M : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] {x y : M} (h : x + x = y + y) : x = y := by
  rw [← two_smul K, ← two_smul K] at h
  exact (smul_right_injective _ (Invertible.ne_zero (2 : K))) h

private noncomputable def evenProjection (q : QuadraticForm F V) :
    CliffordAlgebra q →ₗ[F] CliffordAlgebra.even q :=
  (LinearMap.fst F (evenOdd q 0) (evenOdd q 1)).comp
    (Submodule.prodEquivOfIsCompl (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q)).symm.toLinearMap

omit [Invertible (2 : F)] in
private theorem evenProjection_left (q : QuadraticForm F V) (x : even q) :
    evenProjection q (x : CliffordAlgebra q) = x := by
  let y : evenOdd q 0 := ⟨x.val, x.2⟩
  exact congrArg Prod.fst (Submodule.prodEquivOfIsCompl_symm_apply_left
    (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q) y)

omit [Invertible (2 : F)] in
private theorem evenProjection_double (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    (↑(evenProjection q x) : CliffordAlgebra q) + ↑(evenProjection q x) = x + involute x := by
  let e := Submodule.prodEquivOfIsCompl (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q)
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
  have h : evenProjection q (e (u, v)) = u := by
    change (e.symm (e (u, v))).1 = u
    rw [e.symm_apply_apply]
  rw [h, Submodule.coe_prodEquivOfIsCompl', map_add,
    involute_eq_of_mem_even u.2, involute_eq_of_mem_odd v.2]
  abel

/-- In characteristic different from two, the even algebra is the fixed
subalgebra of the grading involution. -/
theorem mem_even_iff_involute_eq (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    x ∈ even q ↔ involute x = x := by
  constructor
  · exact fun h => involute_eq_of_mem_even h
  · intro h
    have hd := evenProjection_double q x
    rw [h] at hd
    have he : (↑(evenProjection q x) : CliffordAlgebra q) = x :=
      eq_of_add_self_eq_add_self (K := F) hd
    exact he ▸ (evenProjection q x).2

omit [Invertible (2 : F)] in
private theorem isometry_involute {W : Type*} [AddCommGroup W] [Module F W]
    {q : QuadraticForm F V} {r : QuadraticForm F W} (e : q.IsometryEquiv r)
    (x : CliffordAlgebra q) :
    equivOfIsometry e (involute x) = involute (equivOfIsometry e x) := by
  let f := (equivOfIsometry e).toAlgHom
  have h : f.comp involute = involute.comp f := by
    apply CliffordAlgebra.hom_ext
    ext v
    change equivOfIsometry e (involute (ι q v)) = involute (equivOfIsometry e (ι q v))
    simp [equivOfIsometry_apply, map_apply_ι]
  exact AlgHom.congr_fun h x

/-- An isometry of forms induces an algebra equivalence of their even
Clifford algebras. -/
noncomputable def evenEquivOfIsometry {W : Type*} [AddCommGroup W] [Module F W]
    {q : QuadraticForm F V} {r : QuadraticForm F W} (e : q.IsometryEquiv r) :
    even q ≃ₐ[F] even r := by
  let f := equivOfIsometry e
  have hf (x : even q) : f x.val ∈ even r := by
    apply (mem_even_iff_involute_eq _ _).2
    rw [← isometry_involute e, involute_eq_of_mem_even x.2]
  let g := (f.toAlgHom.comp (even q).val).codRestrict (even r) hf
  apply AlgEquiv.ofBijective g
  constructor
  · intro x y h
    apply Subtype.ext
    apply f.injective
    exact congrArg Subtype.val h
  · intro y
    have hy : f.symm y.val ∈ even q := by
      apply (mem_even_iff_involute_eq _ _).2
      rw [show f.symm = equivOfIsometry e.symm from equivOfIsometry_symm e,
        ← isometry_involute e.symm, involute_eq_of_mem_even y.2]
    exact ⟨⟨f.symm y.val, hy⟩, Subtype.ext (f.apply_symm_apply _)⟩

private def evenHomScale (q r : QuadraticForm F V) (u : F) (hu : u ≠ 0)
    (hr : r = u • q) : even q →ₐ[F] even r :=
  even.lift q
    { bilin := u⁻¹ • (even.ι r).bilin
      contract := fun x => by
        change u⁻¹ • (even.ι r).bilin x x = _
        rw [(even.ι r).contract, hr]
        change u⁻¹ • algebraMap F (even (u • q)) (u * q x) =
          algebraMap F (even (u • q)) (q x)
        rw [Algebra.smul_def, ← map_mul, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
      contract_mid := fun x y z => by
        change (u⁻¹ • (even.ι r).bilin x y) * (u⁻¹ • (even.ι r).bilin y z) =
          q y • (u⁻¹ • (even.ι r).bilin x z)
        rw [smul_mul_smul_comm, (even.ι r).contract_mid, hr]
        change (u⁻¹ * u⁻¹) • ((u * q y) • (even.ι (u • q)).bilin x z) =
          q y • (u⁻¹ • (even.ι (u • q)).bilin x z)
        rw [smul_smul, smul_smul]
        congr 1
        field_simp }

omit [Invertible (2 : F)] in
private theorem evenHomScale_ι (q r : QuadraticForm F V) (u : F) (hu : u ≠ 0)
    (hr : r = u • q) (x y : V) :
    evenHomScale q r u hu hr ((even.ι q).bilin x y) = u⁻¹ • (even.ι r).bilin x y :=
  even.lift_ι _ _ _ _

omit [Invertible (2 : F)] in
private theorem evenHomScale_inverse (q r : QuadraticForm F V) (u v : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hr : r = u • q) (hq : q = v • r)
    (huv : u * v = 1) :
    (evenHomScale r q v hv hq).comp (evenHomScale q r u hu hr) = AlgHom.id F _ := by
  apply even.algHom_ext
  apply EvenHom.ext
  ext x y : 2
  change evenHomScale r q v hv hq (evenHomScale q r u hu hr ((even.ι q).bilin x y)) =
    (even.ι q).bilin x y
  rw [evenHomScale_ι, map_smul, evenHomScale_ι, smul_smul, ← mul_inv, huv, inv_one, one_smul]

/-- Multiplying a quadratic form by a nonzero scalar preserves its even
Clifford algebra. -/
noncomputable def evenEquivOfScale (q : QuadraticForm F V) (u : F) (hu : u ≠ 0) :
    even q ≃ₐ[F] even (u • q) := by
  have hq : q = u⁻¹ • (u • q) := by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
  let h := evenHomScale q (u • q) u hu rfl
  let g := evenHomScale (u • q) q u⁻¹ (inv_ne_zero hu) hq
  exact AlgEquiv.ofAlgHom h g
    (evenHomScale_inverse _ _ _ _ (inv_ne_zero hu) hu hq rfl (inv_mul_cancel₀ hu))
    (evenHomScale_inverse _ _ _ _ hu (inv_ne_zero hu) rfl hq (mul_inv_cancel₀ hu))

end PfTenKNEvenCliffordBaseChange

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean#L1927-L2063 (via LTS Wiki)
-- Credit: @xdaybreakerx
namespace PfTenKNHyperbolicClifford

open CliffordAlgebra QuadraticMap PfTenKNWittSplitting
open scoped Matrix

universe uF

variable {F : Type uF} {V : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]

private def generator (q : QuadraticForm F V) :
    V × (F × F) →ₗ[F] Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) where
  toFun x := !![ι q x.1, algebraMap F (CliffordAlgebra q) x.2.1;
    algebraMap F (CliffordAlgebra q) x.2.2, -(ι q x.1)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [neg_add_rev, add_comm]
  map_smul' a x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def, map_mul]

omit [Invertible (2 : F)] in
private theorem generator_square (q : QuadraticForm F V) (x : V × (F × F)) :
    generator q x * generator q x =
      algebraMap F (Matrix (Fin 2) (Fin 2) (CliffordAlgebra q)) ((q.prod (hyperbolicPlane F)) x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply,
      ι_sq_scalar, hyperbolicPlane_apply, map_add, map_mul, mul_comm x.2.1 x.2.2]
  · exact Algebra.commutes _ _
  · rw [Algebra.commutes x.2.1 (ι q x.1)]
    simp
  · rw [Algebra.commutes x.2.2 (ι q x.1)]
    simp
  · exact add_comm _ _

private def matrixRep (q : QuadraticForm F V) :
    CliffordAlgebra (q.prod (hyperbolicPlane F)) →ₐ[F]
      Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) :=
  CliffordAlgebra.lift _ ⟨generator q, generator_square q⟩

omit [Invertible (2 : F)] in
private theorem matrixRep_ι (q : QuadraticForm F V) (x : V × (F × F)) :
    matrixRep q (ι (q.prod (hyperbolicPlane F)) x) = generator q x :=
  CliffordAlgebra.lift_ι_apply _ _ x

private def gradedDiagonal (q : QuadraticForm F V) :
    CliffordAlgebra q →ₐ[F] Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) :=
  (Matrix.diagonalAlgHom F).comp (AlgHom.pi
    (fun i : Fin 2 => if i = 0 then AlgHom.id F _ else involute))

omit [Invertible (2 : F)] in
private theorem gradedDiagonal_in_range (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    gradedDiagonal q x ∈ (matrixRep q).range := by
  let f := CliffordAlgebra.map (QuadraticMap.Isometry.inl q (hyperbolicPlane F))
  have h : (matrixRep q).comp f = gradedDiagonal q := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change matrixRep q (f (ι q v)) = gradedDiagonal q (ι q v)
    rw [show f (ι q v) = ι (q.prod (hyperbolicPlane F)) (v, 0) from map_apply_ι _ _,
      matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, gradedDiagonal]
  exact ⟨f x, AlgHom.congr_fun h x⟩

omit [Invertible (2 : F)] in
private theorem offDiagonal_in_range (q : QuadraticForm F V) :
    Matrix.single (0 : Fin 2) 1 1 ∈ (matrixRep q).range ∧
      Matrix.single (1 : Fin 2) 0 (1 : CliffordAlgebra q) ∈ (matrixRep q).range := by
  constructor
  · refine ⟨ι (q.prod (hyperbolicPlane F)) (0, (1, 0)), ?_⟩
    change matrixRep q (ι (q.prod (hyperbolicPlane F)) _) = _
    rw [matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, Matrix.single]
  · refine ⟨ι (q.prod (hyperbolicPlane F)) (0, (0, 1)), ?_⟩
    change matrixRep q (ι (q.prod (hyperbolicPlane F)) _) = _
    rw [matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, Matrix.single]

omit [Invertible (2 : F)] in
private theorem matrixRep_surjective (q : QuadraticForm F V) :
    Function.Surjective (matrixRep q) := by
  let S := (matrixRep q).range
  obtain ⟨h01, h10⟩ := offDiagonal_in_range q
  have h00 : Matrix.single (0 : Fin 2) 0 (1 : CliffordAlgebra q) ∈ S := by
    have h := S.mul_mem h01 h10
    simpa only [Matrix.single_mul_single_same, one_mul] using h
  have hsingle (i j : Fin 2) (x : CliffordAlgebra q) : Matrix.single i j x ∈ S := by
    have hx : Matrix.single (0 : Fin 2) 0 x ∈ S := by
      have h := S.mul_mem (gradedDiagonal_in_range q x) h00
      convert h using 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gradedDiagonal, Matrix.single, Matrix.diagonal_apply, Matrix.mul_apply]
    have h01x : Matrix.single (0 : Fin 2) 1 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, mul_one] using S.mul_mem hx h01
    have h10x : Matrix.single (1 : Fin 2) 0 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, one_mul] using S.mul_mem h10 hx
    have h11x : Matrix.single (1 : Fin 2) 1 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, one_mul] using S.mul_mem h10 h01x
    fin_cases i <;> fin_cases j
    · exact hx
    · exact h01x
    · exact h10x
    · exact h11x
  intro A
  show A ∈ S
  rw [Matrix.matrix_eq_sum_single A]
  exact sum_mem fun i _ => sum_mem fun j _ => hsingle i j (A i j)

private noncomputable def cliffordBasis (q : QuadraticForm F V) [FiniteDimensional F V] :
    Module.Basis (Finset (Fin (Module.finrank F V))) F (CliffordAlgebra q) :=
  (Module.finBasis F V).ExteriorAlgebra.map (CliffordAlgebra.equivExterior q).symm

theorem finrank_clifford (q : QuadraticForm F V) [FiniteDimensional F V] :
    Module.finrank F (CliffordAlgebra q) = 2 ^ Module.finrank F V := by
  rw [Module.finrank_eq_card_basis (cliffordBasis q), Fintype.card_finset, Fintype.card_fin]

/-- Adjoining a hyperbolic plane gives two-by-two matrices over the original Clifford algebra. -/
noncomputable def hyperbolicPlaneEquiv (q : QuadraticForm F V) [FiniteDimensional F V] :
    CliffordAlgebra (q.prod (hyperbolicPlane F)) ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) := by
  letI : FiniteDimensional F (CliffordAlgebra q) := Module.Finite.of_basis (cliffordBasis q)
  letI : FiniteDimensional F (CliffordAlgebra (q.prod (hyperbolicPlane F))) :=
    Module.Finite.of_basis (cliffordBasis (q.prod (hyperbolicPlane F)))
  have hrank : Module.finrank F (CliffordAlgebra (q.prod (hyperbolicPlane F))) =
      Module.finrank F (Matrix (Fin 2) (Fin 2) (CliffordAlgebra q)) := by
    rw [finrank_clifford, Module.finrank_matrix, finrank_clifford, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self, Fintype.card_fin, pow_add]
    ring
  have hsurj := matrixRep_surjective q
  exact AlgEquiv.ofBijective (matrixRep q)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (matrixRep q).toLinearMap) hrank).mpr hsurj, hsurj⟩

end PfTenKNHyperbolicClifford

end Kap15
