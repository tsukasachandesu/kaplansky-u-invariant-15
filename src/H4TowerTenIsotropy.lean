import H4TowerTenVolume
import H4TowerTenPairs

/-! # Rank-ten isotropy from the signed discriminant and split Clifford algebra

Proof by @xdaybreakerx (OpenMathAgents). Extracted from the supplied Q9class.lean,
retaining the original namespaces, for H4 on Lean 4.33.1.
https://github.com/lefttosolve2/open-math-agents/blob/04d677676a74a0d74fabcbf0aeafd8382e3a85bf/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

namespace PfTenKNRankTenIsotropy

open QuadraticMap CliffordAlgebra PfTenKNWittSplitting PfTenKNSplitSpinor
open PfTenKNFivePairs PfTenKNCliffordVolume
open scoped Matrix TensorProduct

section AlgClosedIsometry

variable {E : Type*} [Field E] [IsAlgClosed E] [Invertible (2 : E)]

omit [Invertible (2 : E)] in
private theorem exists_sq_eq (c : E) : ∃ r : E, r ^ 2 = c :=
  IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)

private def pairEven (k : Fin 5) : Fin 10 := ⟨2 * k.val, by omega⟩
private def pairOdd (k : Fin 5) : Fin 10 := ⟨2 * k.val + 1, by omega⟩

/-- Over an algebraically closed field of characteristic not two, every
nondegenerate diagonal ten-form is isometric to five hyperbolic planes. -/
noncomputable def diagTenIsoHyperbolic (w : Fin 10 → E) (hw : ∀ i, w i ≠ 0) :
    (weightedSumSquares E w).IsometryEquiv (hyperbolicSum E 5) := by
  classical
  let α : Fin 5 → E := fun k => Classical.choose (exists_sq_eq (w (pairEven k)))
  let β : Fin 5 → E := fun k => Classical.choose (exists_sq_eq (-w (pairOdd k)))
  have hαsq (k : Fin 5) : (α k) ^ 2 = w (pairEven k) :=
    Classical.choose_spec (exists_sq_eq (w (pairEven k)))
  have hβsq (k : Fin 5) : (β k) ^ 2 = -w (pairOdd k) :=
    Classical.choose_spec (exists_sq_eq (-w (pairOdd k)))
  have hα (k : Fin 5) : α k ≠ 0 := by
    intro h
    have := hαsq k
    rw [h, zero_pow (by decide : 2 ≠ 0)] at this
    exact hw (pairEven k) this.symm
  have hβ (k : Fin 5) : β k ≠ 0 := by
    intro h
    have := hβsq k
    rw [h, zero_pow (by decide : 2 ≠ 0)] at this
    exact neg_ne_zero.mpr (hw (pairOdd k)) this.symm
  have h2 : (2 : E) ≠ 0 := Invertible.ne_zero (2 : E)
  let toFun : (Fin 10 → E) → (Fin 5 → E × E) := fun x k =>
    (α k * x (pairEven k) + β k * x (pairOdd k),
     α k * x (pairEven k) - β k * x (pairOdd k))
  let invFun : (Fin 5 → E × E) → (Fin 10 → E) := fun y i =>
    let k : Fin 5 := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then
      ((y k).1 + (y k).2) * (2 * α k)⁻¹
    else
      ((y k).1 - (y k).2) * (2 * β k)⁻¹
  let lin : (Fin 10 → E) ≃ₗ[E] (Fin 5 → E × E) :=
    { toFun := toFun
      invFun := invFun
      map_add' := fun x y => by
        funext k
        ext <;> simp [toFun] <;> ring
      map_smul' := fun c x => by
        funext k
        ext <;> simp [toFun] <;> ring
      left_inv := fun x => by
        funext i
        fin_cases i <;>
          simp [invFun, toFun, pairEven, pairOdd] <;>
          field_simp [h2, hα, hβ] <;> ring
      right_inv := fun y => by
        funext k
        fin_cases k <;>
          ext <;>
          simp [invFun, toFun, pairEven, pairOdd] <;>
          field_simp [h2, hα, hβ] <;> ring }
  refine ⟨lin, fun x => ?_⟩
  change hyperbolicSum E 5 (toFun x) = weightedSumSquares E w x
  simp only [hyperbolicSum, QuadraticMap.pi_apply, hyperbolicPlane_apply,
    weightedSumSquares_apply, smul_eq_mul, toFun]
  have hpair (k : Fin 5) :
      (α k * x (pairEven k) + β k * x (pairOdd k)) *
        (α k * x (pairEven k) - β k * x (pairOdd k)) =
      w (pairEven k) * (x (pairEven k) * x (pairEven k)) +
        w (pairOdd k) * (x (pairOdd k) * x (pairOdd k)) := by
    have h1 := hαsq k
    have h2' := hβsq k
    calc
      _ = (α k) ^ 2 * (x (pairEven k) * x (pairEven k)) -
            (β k) ^ 2 * (x (pairOdd k) * x (pairOdd k)) := by ring
      _ = w (pairEven k) * (x (pairEven k) * x (pairEven k)) -
            (-w (pairOdd k)) * (x (pairOdd k) * x (pairOdd k)) := by rw [h1, h2']
      _ = _ := by ring
  simp_rw [hpair]
  simp [Fin.sum_univ_succ, pairEven, pairOdd]
  ring

end AlgClosedIsometry

section BaseChangeAndSpinor

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private noncomputable def matrixBaseChangeEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (E ⊗[F] Matrix ι ι F) ≃ₐ[E] Matrix ι ι E :=
  AlgEquiv.ofRingEquiv (f := (matrixEquivTensor ι F E).symm.toRingEquiv) (fun a => by
    change (matrixEquivTensor ι F E).symm (a ⊗ₜ[F] (1 : Matrix ι ι F)) =
      algebraMap E (Matrix ι ι E) a
    rw [matrixEquivTensor_apply_symm]
    ext x y
    by_cases h : x = y
    · subst y
      simp [Matrix.algebraMap_matrix_apply]
    · simp [Matrix.algebraMap_matrix_apply, h])

private theorem matrixBaseChangeEquiv_tmul (ι : Type*) [Fintype ι] [DecidableEq ι]
    (a : E) (M : Matrix ι ι F) :
    matrixBaseChangeEquiv (F := F) (E := E) ι (a ⊗ₜ[F] M) = a • M.map (algebraMap F E) := by
  change (matrixEquivTensor ι F E).symm (a ⊗ₜ[F] M) = a • M.map (algebraMap F E)
  rw [matrixEquivTensor_apply_symm]

private theorem matrixBaseChangeEquiv_one_tmul (ι : Type*) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F) :
    matrixBaseChangeEquiv (F := F) (E := E) ι ((1 : E) ⊗ₜ[F] M) = M.map (algebraMap F E) := by
  rw [matrixBaseChangeEquiv_tmul, one_smul]

private noncomputable def matrixToEndEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι E ≃ₐ[E] Module.End E (ι → E) :=
  AlgEquiv.ofLinearEquiv Matrix.toLin'
    (by exact Matrix.toLin'_one)
    (fun A B => by
      change Matrix.toLin' (A * B) = Matrix.toLin' A ∘ₗ Matrix.toLin' B
      exact Matrix.toLin'_mul A B)

private noncomputable def extendMatrixPresentation [Invertible (2 : F)]
    (w : Fin 10 → F)
    (e : CliffordAlgebra (weightedSumSquares F w) ≃ₐ[F] Matrix (Fin 32) (Fin 32) F) :
    CliffordAlgebra (weightedSumSquares E (fun i => algebraMap F E (w i))) ≃ₐ[E]
      Matrix (Fin 32) (Fin 32) E :=
  (CliffordAlgebra.equivOfIsometry
      (PfTenKNWittBaseChange.baseChangeDiagonal (F := F) (E := E) w)).symm.trans
    ((CliffordAlgebra.equivBaseChange E (weightedSumSquares F w)).trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e).trans
        (matrixBaseChangeEquiv (F := F) (E := E) (Fin 32))))

private theorem extendMatrixPresentation_ι_single [Invertible (2 : F)]
    (w : Fin 10 → F)
    (e : CliffordAlgebra (weightedSumSquares F w) ≃ₐ[F] Matrix (Fin 32) (Fin 32) F)
    (i : Fin 10) :
    extendMatrixPresentation (E := E) w e
        (ι (weightedSumSquares E (fun j => algebraMap F E (w j))) (Pi.single i 1)) =
      (e (ι (weightedSumSquares F w) (Pi.single i 1))).map (algebraMap F E) := by
  let qF := weightedSumSquares F w
  let qE := weightedSumSquares E (fun j => algebraMap F E (w j))
  let iso := PfTenKNWittBaseChange.baseChangeDiagonal (F := F) (E := E) w
  have hsymm : iso.symm (Pi.single i (1 : E)) = (1 : E) ⊗ₜ[F] Pi.single i (1 : F) := by
    apply iso.injective
    change iso (iso.symm (Pi.single i (1 : E))) = _
    rw [iso.apply_symm_apply]
    change Pi.single i (1 : E) =
      TensorProduct.piScalarRight F E E (Fin 10) ((1 : E) ⊗ₜ[F] Pi.single i (1 : F))
    funext j
    simp [TensorProduct.piScalarRightHom_tmul, Pi.single_apply]
  change matrixBaseChangeEquiv (F := F) (E := E) (Fin 32)
    (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e
      (CliffordAlgebra.equivBaseChange E qF
        ((CliffordAlgebra.equivOfIsometry iso).symm (ι qE (Pi.single i 1))))) = _
  rw [CliffordAlgebra.equivOfIsometry_symm, CliffordAlgebra.equivOfIsometry_apply,
    CliffordAlgebra.map_apply_ι]
  change matrixBaseChangeEquiv (F := F) (E := E) (Fin 32)
    (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e
      (CliffordAlgebra.equivBaseChange E qF
        (ι (QuadraticForm.baseChange E qF) (iso.symm (Pi.single i 1))))) = _
  rw [hsymm]
  have hbc : CliffordAlgebra.equivBaseChange E qF
      (ι (QuadraticForm.baseChange E qF) ((1 : E) ⊗ₜ[F] Pi.single i (1 : F))) =
      (1 : E) ⊗ₜ[F] ι qF (Pi.single i 1) := by
    change CliffordAlgebra.toBaseChange E qF
      (ι (QuadraticForm.baseChange E qF) ((1 : E) ⊗ₜ[F] Pi.single i (1 : F))) = _
    simp [CliffordAlgebra.toBaseChange_ι]
  rw [hbc]
  have hcongr : Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e
      ((1 : E) ⊗ₜ[F] ι qF (Pi.single i 1)) =
      (1 : E) ⊗ₜ[F] e (ι qF (Pi.single i 1)) := rfl
  rw [hcongr, matrixBaseChangeEquiv_one_tmul]

private theorem extendMatrixPresentation_diagonalVolume [Invertible (2 : F)]
    (w : Fin 10 → F)
    (e : CliffordAlgebra (weightedSumSquares F w) ≃ₐ[F] Matrix (Fin 32) (Fin 32) F) :
    extendMatrixPresentation (E := E) w e
        (diagonalVolume (fun j => algebraMap F E (w j))) =
      (e (diagonalVolume w)).map (algebraMap F E) := by
  let f := algebraMap F E
  let eE := extendMatrixPresentation (E := E) w e
  let mapMat : Matrix (Fin 32) (Fin 32) F →+* Matrix (Fin 32) (Fin 32) E :=
    RingHom.mapMatrix f
  have hlist (l : List (Fin 10)) :
      eE (l.map (fun i => ι (weightedSumSquares E (fun j => f (w j))) (Pi.single i 1))).prod =
        mapMat (e (l.map (fun i => ι (weightedSumSquares F w) (Pi.single i 1))).prod) := by
    induction l with
    | nil => simp [map_one]
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih]
      congr 1
      exact extendMatrixPresentation_ι_single (E := E) w e i
  exact hlist (Finset.univ : Finset (Fin 10)).toList

private theorem scalar_of_commute_all_end {n : ℕ}
    (C : Module.End E (Spinors E n))
    (hcomm : ∀ g : Module.End E (Spinors E n), C * g = g * C) :
    ∃ c : E, C = c • (1 : Module.End E (Spinors E n)) := by
  let b₀ : Fin n → Bool := fun _ => false
  let c : E := C (Pi.single b₀ 1) b₀
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro s
  have hs : s = ∑ t : Fin n → Bool, s t • Pi.single t (1 : E) := by
    funext u
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hs, map_sum]
  simp only [LinearMap.map_smul, LinearMap.smul_apply, Module.End.one_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  let Et : Module.End E (Spinors E n) :=
    { toFun := fun u => u b₀ • Pi.single t (1 : E)
      map_add' := fun u v => by simp [add_smul]
      map_smul' := fun r u => by simp [mul_smul] }
  have hEq := LinearMap.congr_fun (hcomm Et) (Pi.single b₀ 1)
  change C (Et (Pi.single b₀ 1)) = Et (C (Pi.single b₀ 1)) at hEq
  have hCt : C (Pi.single t 1) = c • Pi.single t 1 := by simpa [Et, c] using hEq
  rw [hCt, smul_comm]

private theorem end_commute_cliffordAction {n : ℕ} [Invertible (2 : E)]
    (C : Module.End E (Spinors E n))
    (h : ∀ v : Vectors E n, C * vectorAction n v = vectorAction n v * C) :
    ∀ g : Module.End E (Spinors E n), C * g = g * C := by
  have hcl : ∀ x : CliffordAlgebra (hyperbolicSum E n),
      C * cliffordAction n x = cliffordAction n x * C := by
    intro x
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      apply LinearMap.ext
      intro s
      simp [Algebra.algebraMap_eq_smul_one]
    | ι v =>
      apply LinearMap.ext
      intro s
      have := LinearMap.congr_fun (h v) s
      change C (action n v s) = action n v (C s) at this
      simpa [cliffordAction_ι] using this
    | mul x y hx hy =>
      rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
    | add x y hx hy =>
      rw [map_add, mul_add, add_mul, hx, hy]
  intro g
  obtain ⟨x, rfl⟩ := (cliffordActionEquiv (F := E) n).surjective g
  exact hcl x

end BaseChangeAndSpinor

section RankTenIsotropy

variable {F : Type*} [Field F] [Invertible (2 : F)]

/-- A nondegenerate ten-form over a field of characteristic not two with square
signed discriminant and split full Clifford algebra is isotropic. -/
theorem rank_ten_isotropic_of_split (w : Fin 10 → F) (hw : ∀ i, w i ≠ 0)
    (hdisc : ∃ s : F, s ^ 2 = -(∏ i, w i))
    (he : Nonempty (CliffordAlgebra (weightedSumSquares F w) ≃ₐ[F] Matrix (Fin 32) (Fin 32) F)) :
    ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, w i * x i ^ 2) = 0 := by
  classical
  obtain ⟨s, hs⟩ := hdisc
  obtain ⟨e⟩ := he
  let qF := weightedSumSquares F w
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
    exact neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hw i) hs.symm
  let z : CliffordAlgebra qF := s⁻¹ • diagonalVolume w
  have hzsq : z * z = 1 := by
    have hvol := diagonalVolume_sq w 5 (by decide)
    have hsign : (-1 : F) ^ 5 = -1 := by norm_num
    rw [hsign, neg_one_mul, ← hs] at hvol
    change (s⁻¹ • diagonalVolume w) * (s⁻¹ • diagonalVolume w) = 1
    rw [smul_mul_smul_comm, hvol, Algebra.smul_def, ← map_mul]
    have h1 : s⁻¹ * s⁻¹ * s ^ 2 = 1 := by field_simp [hs0]
    rw [h1, map_one]
  have hzanti (x : Fin 10 → F) : z * ι qF x = -(ι qF x * z) := by
    have ha := diagonalVolume_anti w 5 (by decide) x
    have h1 : diagonalVolume w * ι qF x = -(ι qF x * diagonalVolume w) :=
      eq_neg_of_add_eq_zero_right ha
    change (s⁻¹ • diagonalVolume w) * ι qF x = -(ι qF x * (s⁻¹ • diagonalVolume w))
    rw [smul_mul_assoc, mul_smul_comm, h1, smul_neg]
  let Z : Matrix (Fin 32) (Fin 32) F := e z
  have hZsq : Z * Z = 1 := by
    change e z * e z = 1
    rw [← map_mul, hzsq, map_one]
  have hZne : Z ≠ -1 := by
    intro h
    have hzeq : z = -1 := e.injective (by simpa [Z] using h)
    have hanti0 := hzanti (Pi.single 0 1)
    rw [hzeq, neg_one_mul, mul_neg_one, neg_neg] at hanti0
    have h2ι : (2 : F) • ι qF (Pi.single 0 1) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hanti0.symm
    have hι0 : ι qF (Pi.single 0 1) = 0 :=
      (smul_eq_zero.mp h2ι).resolve_left (Invertible.ne_zero (2 : F))
    have hsq0 : algebraMap F (CliffordAlgebra qF) (w 0) = 0 := by
      have := ι_sq_scalar qF (Pi.single 0 1)
      rw [hι0, zero_mul] at this
      simpa [qF, weightedSumSquares_apply, Pi.single_apply] using this.symm
    have hm0 : algebraMap F (Matrix (Fin 32) (Fin 32) F) (w 0) = 0 := by
      simpa using congrArg e hsq0
    have hw0 : w 0 = 0 := by
      have h00 := congrArg (fun M : Matrix (Fin 32) (Fin 32) F => M 0 0) hm0
      simpa [Matrix.algebraMap_matrix_apply] using h00
    exact hw 0 hw0
  have h1Zne : (1 : Matrix (Fin 32) (Fin 32) F) + Z ≠ 0 := by
    intro h
    exact hZne (eq_neg_of_add_eq_zero_right h)
  have hexrc : ∃ r c : Fin 32, ((1 : Matrix (Fin 32) (Fin 32) F) + Z) r c ≠ 0 := by
    by_contra! hall
    apply h1Zne
    ext r c
    exact hall r c
  obtain ⟨r₀, c₀, hrc⟩ := hexrc
  let v₀ : Fin 32 → F := ((1 : Matrix (Fin 32) (Fin 32) F) + Z) *ᵥ Pi.single c₀ 1
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have hr := congrFun h r₀
    simp only [v₀, Matrix.mulVec_single_one, Pi.zero_apply] at hr
    exact hrc hr
  have hZv₀ : Z *ᵥ v₀ = v₀ := by
    simp only [v₀, Matrix.mulVec_mulVec, mul_add, mul_one, hZsq, add_comm Z 1]
  -- Build the 32 × 10 matrix of vector action on v₀
  let A : Matrix (Fin 32) (Fin 10) F :=
    fun r i => (e (ι qF (Pi.single i 1)) *ᵥ v₀) r
  have hA_apply (x : Fin 10 → F) : A *ᵥ x = e (ι qF x) *ᵥ v₀ := by
    have hx : x = ∑ i : Fin 10, x i • Pi.single i (1 : F) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hιx : ι qF x = ∑ i : Fin 10, x i • ι qF (Pi.single i 1) := by
      conv_lhs => rw [hx]
      simp only [map_sum, LinearMap.map_smul]
    rw [hιx, map_sum]
    funext r
    simp only [Matrix.mulVec, dotProduct, A, Matrix.sum_apply, map_smul,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  -- Extend scalars to the algebraic closure E
  let E := AlgebraicClosure F
  let f : F →+* E := algebraMap F E
  let : Invertible (2 : E) := Invertible.map f (2 : F)
  let wE : Fin 10 → E := fun i => f (w i)
  have hwE : ∀ i, wE i ≠ 0 := fun i => (map_ne_zero f).mpr (hw i)
  let qE := weightedSumSquares E wE
  let eE : CliffordAlgebra qE ≃ₐ[E] Matrix (Fin 32) (Fin 32) E :=
    extendMatrixPresentation (E := E) w e
  let iso : qE.IsometryEquiv (hyperbolicSum E 5) := diagTenIsoHyperbolic wE hwE
  let eH : CliffordAlgebra (hyperbolicSum E 5) ≃ₐ[E] Module.End E (Fin 32 → E) :=
    (CliffordAlgebra.equivOfIsometry iso).symm.trans
      (eE.trans (matrixToEndEquiv (Fin 32)))
  obtain ⟨T, hT⟩ := exists_intertwiner (F := E) 5 eH
  let v₀E : Fin 32 → E := fun r => f (v₀ r)
  let s₀ : Spinors E 5 := T v₀E
  have hs₀ : s₀ ≠ 0 := by
    intro h
    have hv0E : v₀E = 0 := T.injective (by simpa [s₀] using h)
    apply hv₀
    funext r
    exact (map_eq_zero f).mp (congrFun hv0E r)
  -- Transport Z to Spinors E 5
  let ZE : Matrix (Fin 32) (Fin 32) E := Z.map f
  let Z' : Module.End E (Spinors E 5) :=
    T.conjAlgEquiv E (Matrix.toLin' ZE)
  have hZ'sq : Z' * Z' = 1 := by
    rw [← map_mul]
    have hZEsq : ZE * ZE = 1 := by
      change Z.map f * Z.map f = 1
      rw [← Matrix.map_mul, hZsq, Matrix.map_one f (map_zero f) (map_one f)]
    have hlin : Matrix.toLin' ZE * Matrix.toLin' ZE = 1 := by
      change Matrix.toLin' ZE ∘ₗ Matrix.toLin' ZE = 1
      rw [← Matrix.toLin'_mul, hZEsq, Matrix.toLin'_one]
      rfl
    rw [hlin, map_one]
  have hZ's₀ : Z' s₀ = s₀ := by
    change T (ZE *ᵥ T.symm (T v₀E)) = T v₀E
    rw [T.symm_apply_apply]
    congr 1
    funext r
    have hrow := congrFun hZv₀ r
    have := congrArg f hrow
    simpa [ZE, v₀E, Matrix.mulVec, dotProduct, map_sum, map_mul] using this
  have hZE_eq : ZE = eE (f s⁻¹ • diagonalVolume wE) := by
    have h1 : ZE = (e (s⁻¹ • diagonalVolume w)).map f := rfl
    rw [h1, map_smul, map_smul, extendMatrixPresentation_diagonalVolume (E := E) w e]
    ext r c
    simp [Matrix.map_apply, map_mul, f]
  have hZ'anti (v : Vectors E 5) : Z' * vectorAction 5 v = -(vectorAction 5 v * Z') := by
    have hx := diagonalVolume_anti wE 5 (by decide) (iso.symm v)
    have h1 : (f s⁻¹ • diagonalVolume wE) * ι qE (iso.symm v) =
        -(ι qE (iso.symm v) * (f s⁻¹ • diagonalVolume wE)) := by
      have := eq_neg_of_add_eq_zero_right hx
      rw [smul_mul_assoc, mul_smul_comm, this, smul_neg]
    have h2 : ZE * eE (ι qE (iso.symm v)) = -(eE (ι qE (iso.symm v)) * ZE) := by
      rw [hZE_eq, ← map_mul, h1, map_neg, map_mul]
    have h3 : Matrix.toLin' ZE * eH (ι (hyperbolicSum E 5) v) =
        -(eH (ι (hyperbolicSum E 5) v) * Matrix.toLin' ZE) := by
      have heHv : eH (ι (hyperbolicSum E 5) v) = Matrix.toLin' (eE (ι qE (iso.symm v))) := by
        simp only [eH, AlgEquiv.trans_apply, CliffordAlgebra.equivOfIsometry_symm,
          CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
        rfl
      rw [heHv]
      change Matrix.toLin' ZE ∘ₗ Matrix.toLin' (eE (ι qE (iso.symm v))) =
        -(Matrix.toLin' (eE (ι qE (iso.symm v))) ∘ₗ Matrix.toLin' ZE)
      rw [← Matrix.toLin'_mul, h2, map_neg, Matrix.toLin'_mul]
    have h4 : T.conjAlgEquiv E (eH (ι (hyperbolicSum E 5) v)) = vectorAction 5 v := by
      apply LinearMap.ext
      intro s'
      change T (eH (ι (hyperbolicSum E 5) v) (T.symm s')) = action 5 v s'
      rw [hT, T.apply_symm_apply]
    have h5 := congrArg (T.conjAlgEquiv E) h3
    simpa only [map_mul, map_neg, h4, Z'] using h5
  let C : Module.End E (Spinors E 5) := Z' * grading 5
  have hCcomm : ∀ g : Module.End E (Spinors E 5), C * g = g * C := by
    apply end_commute_cliffordAction
    intro v
    have hg : grading 5 * vectorAction 5 v = -(vectorAction 5 v * grading 5) := by
      apply LinearMap.ext
      intro s'
      exact grading_action 5 v s'
    calc
      C * vectorAction 5 v = Z' * (grading 5 * vectorAction 5 v) := mul_assoc _ _ _
      _ = Z' * -(vectorAction 5 v * grading 5) := by rw [hg]
      _ = -(Z' * vectorAction 5 v) * grading 5 := by
        apply LinearMap.ext
        intro s'
        simp [Module.End.mul_apply]
      _ = -(-(vectorAction 5 v * Z')) * grading 5 := by rw [hZ'anti v]
      _ = vectorAction 5 v * C := by rw [neg_neg, mul_assoc]
  obtain ⟨c, hc⟩ := scalar_of_commute_all_end C hCcomm
  have hgg : grading (F := E) 5 * grading (F := E) 5 = 1 := by
    apply LinearMap.ext
    intro s'
    exact grading_involutive 5 s'
  have hZ'eq : Z' = c • grading 5 := by
    calc
      Z' = Z' * (grading 5 * grading 5) := by rw [hgg, mul_one]
      _ = C * grading 5 := (mul_assoc _ _ _).symm
      _ = (c • (1 : Module.End E (Spinors E 5))) * grading 5 := by rw [hc]
      _ = c • grading 5 := by rw [smul_mul_assoc, one_mul]
  have hcsq : c * c = 1 := by
    have h1 : (c * c) • (1 : Module.End E (Spinors E 5)) = 1 := by
      calc
        (c * c) • (1 : Module.End E (Spinors E 5))
            = (c • grading 5) * (c • grading 5) := by
                rw [smul_mul_smul_comm, hgg]
        _ = Z' * Z' := by rw [← hZ'eq]
        _ = 1 := hZ'sq
    have hb := congrFun (LinearMap.congr_fun h1 (Pi.single (fun _ => false) 1)) (fun _ => false)
    simpa using hb
  have hcpm : c = 1 ∨ c = -1 := by
    have h0 : (c - 1) * (c + 1) = 0 := by linear_combination hcsq
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hg₀ : grading 5 s₀ = s₀ ∨ grading 5 s₀ = -s₀ := by
    have hZs : c • grading 5 s₀ = s₀ := by
      simpa [hZ'eq] using hZ's₀
    rcases hcpm with rfl | rfl
    · exact Or.inl (by simpa using hZs)
    · exact Or.inr (by rw [neg_one_smul] at hZs; exact neg_eq_iff_eq_neg.mp hZs)
  -- Apply the five-pair spinor annihilator theorem
  obtain ⟨v, hv, hvs⟩ := exists_annihilator hs₀ hg₀
  let xE : Fin 10 → E := iso.symm v
  have hxE : xE ≠ 0 := by
    intro h
    exact hv (iso.symm.injective (by simpa [xE] using h))
  have hAxE : A.map f *ᵥ xE = 0 := by
    have hAv : eH (ι (hyperbolicSum E 5) v) v₀E = 0 := by
      apply T.injective
      rw [hT, map_zero]
      exact hvs
    have heHv : eE (ι qE xE) *ᵥ v₀E = 0 := by
      simpa [eH, xE, AlgEquiv.trans_apply, CliffordAlgebra.equivOfIsometry_symm,
        CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι,
        matrixToEndEquiv] using hAv
    have hxdecomp : xE = ∑ i : Fin 10, xE i • Pi.single i (1 : E) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hιxE : ι qE xE = ∑ i : Fin 10, xE i • ι qE (Pi.single i 1) := by
      conv_lhs => rw [hxdecomp]
      simp only [map_sum, LinearMap.map_smul]
    rw [← heHv, hιxE, map_sum]
    have hcol (i : Fin 10) (r : Fin 32) :
        (A.map f) r i = (eE (ι qE (Pi.single i 1)) *ᵥ v₀E) r := by
      change f (A r i) = _
      simp only [A, Matrix.mulVec, dotProduct, map_sum, map_mul, v₀E]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      exact (congrFun (congrFun (extendMatrixPresentation_ι_single (E := E) w e i) r) j).symm
    funext r
    simp only [Matrix.mulVec, dotProduct, hcol, Matrix.sum_apply, map_smul,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    calc
      ∑ i : Fin 10, (eE (ι qE (Pi.single i 1)) r j) * v₀E j * xE i
          = ∑ i : Fin 10, (xE i * (eE (ι qE (Pi.single i 1)) r j)) * v₀E j :=
            Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (∑ i : Fin 10, xE i * (eE (ι qE (Pi.single i 1)) r j)) * v₀E j :=
            (Finset.sum_mul _ _ _).symm
  -- Descend the nonzero kernel vector from E back to F
  obtain ⟨x, hx, hAx⟩ := exists_kernel_vector_of_map f A ⟨xE, hxE, hAxE⟩
  refine ⟨x, hx, ?_⟩
  rw [hA_apply] at hAx
  have hsq : qF x • v₀ = 0 := by
    have h1 := congrArg (fun u => e (ι qF x) *ᵥ u) hAx
    simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← map_mul, ι_sq_scalar] at h1
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec] using h1
  have hqx : qF x = 0 := (smul_eq_zero.mp hsq).resolve_right hv₀
  simpa [qF, weightedSumSquares_apply, pow_two] using hqx

end RankTenIsotropy
end PfTenKNRankTenIsotropy

#check PfTenKNRankTenIsotropy.rank_ten_isotropic_of_split
#print axioms PfTenKNRankTenIsotropy.rank_ten_isotropic_of_split
