import FrameDomain

/-! # 四つの反交換作用から斜体上の行列作用を作る

行列の係数は元の体の上で取る。小さい斜体の条件を後で適用するため、
表現空間が基礎体上有限次元であるとは仮定しない。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil
open Module CliffordAlgebra Index Nine
set_option maxHeartbeats 690000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F A : Type} [Field F] [Ring A] [Algebra F A] [NeZero (2:F)]

/-- A proper quotient still contains a frame. Its dimension cannot drop. -/
theorem frame_simple [Nontrivial A] [FiniteDimensional F A] {w : Fin 4 → F}
    (hw : ∀ i, w i ≠ 0) (g : Fin 4 → A)
    (hs : ∀ i, g i * g i = algebraMap F A (w i))
    (ht : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (bound : finrank F A ≤ 16) : IsSimpleRing A := by
  apply isSimpleRing_iff_isTwoSided_imp.mpr
  refine ⟨inferInstance,fun I hI => ?_⟩
  by_cases top : I = ⊤
  · exact Or.inr top
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr top
  let p := Ideal.Quotient.mkₐ F I
  have surj : Function.Surjective p.toLinearMap := Ideal.Quotient.mk_surjective
  have : Module.Finite F (A ⧸ I) := Module.Finite.of_surjective _ surj
  have dim : 16 ≤ finrank F (A ⧸ I) := by
    by_contra! lt
    apply no_frame_below_pow (K:=F) (A:=A ⧸ I) (I:=Fin 4) (by decide)
      (by simpa using lt) w hw
    refine ⟨p ∘ g,?_,?_⟩
    · intro i
      simp only [Function.comp_apply,pow_two,← map_mul,hs,AlgHom.commutes]
    · intro i j ne
      simp only [Function.comp_apply,← map_mul,ht i j ne,map_neg]
  have eq := le_antisymm (bound.trans dim) (LinearMap.finrank_le_finrank_of_surjective surj)
  have inj : Function.Injective p.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr surj
  left
  apply eq_bot_iff.mpr
  intro x hx
  show x = 0
  apply inj
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

/-- This version of `division_of_frame` works in a possibly infinite-dimensional
    target and retains a representation of all matrix units. -/
theorem frame_matrix_precise [Nontrivial A] {w : Fin 4 → F} (hw : ∀ i, w i ≠ 0)
    (g : Fin 4 → A) (hs : ∀ i, g i * g i = algebraMap F A (w i))
    (ht : ∀ i j, i ≠ j → g i * g j = -(g j * g i)) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type) (_ : DivisionRing D) (_ : Algebra F D)
      (_ : Module.Finite F D) (ρ : Matrix (Fin n) (Fin n) D →ₐ[F] A),
      finrank F D ≤ 16 ∧ (finrank F D = 16 → Frame (A:=D) w) ∧ ∀ i, g i ∈ ρ.range := by
  let : Invertible (2:F) := invertibleOfNonzero (NeZero.ne _)
  let a : Fin 5 → F := Fin.cons (α:=fun _ => F) (-1) w
  have ha : ∀ i, a i ≠ 0 := by
    intro i
    cases i using Fin.cases with
    | zero => simp [a]
    | succ i => simpa [a] using hw i
  let e := removeLine (neg_ne_zero.mpr (inv_ne_zero (ha 0))) (diagonalIsometry a (ha 0))
  have he : (fun i : Fin 4 => -(a 0)⁻¹ * a i.succ) = w := by
    funext i
    simp [a]
  let f : CliffordAlgebra (Diag w) →ₐ[F] A :=
    CliffordAlgebra.lift _ ⟨letters g,letters_square hs ht⟩
  let e' : even (Diag a) ≃ₐ[F] CliffordAlgebra (Diag w) := he ▸ e
  let v := f.comp e'.toAlgHom
  have hmem (i) : g i ∈ v.range := by
    let x := ι (Diag w) (Pi.single i 1)
    refine ⟨e'.symm x,?_⟩
    change f (e' (e'.symm x)) = _
    rw [e'.apply_symm_apply]
    change (CliffordAlgebra.lift _ _) (ι (Diag w) _) = _
    rw [CliffordAlgebra.lift_ι_apply]
    change (∑ j, (Pi.single i 1 : Fin 4 → F) j • g j) = g i
    simp [Pi.single_apply]
  obtain ⟨hf,hr,_⟩ := cliffordEven_finrank_and_center (n:=2) a ha
  have hv : Module.Finite F v.range := Module.Finite.of_surjective
    v.rangeRestrict.toLinearMap v.rangeRestrict_surjective
  have bound : finrank F v.range ≤ 16 := v.toLinearMap.finrank_range_le.trans hr.le
  have : IsSimpleRing v.range := frame_simple hw (fun i => ⟨g i,hmem i⟩)
    (fun i => Subtype.ext (hs i)) (fun i j h => Subtype.ext (ht i j h)) bound
  have : IsArtinianRing v.range := IsArtinianRing.of_finite F _
  obtain ⟨n,hn,D,div,alg,finite,⟨φ⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F v.range
  refine ⟨n,hn,D,div,alg,finite,v.range.val.comp φ.symm.toAlgHom,?_,?_,fun i => ?_⟩
  · rw [φ.toLinearEquiv.finrank_eq,finrank_matrix,Fintype.card_fin] at bound
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (NeZero.pos n) (NeZero.pos n))).trans bound
  · intro hd
    rw [φ.toLinearEquiv.finrank_eq,finrank_matrix,Fintype.card_fin,hd] at bound
    have hn1 : n = 1 := by
      have := NeZero.pos n
      nlinarith
    subst n
    let x (i) : v.range := ⟨g i,hmem i⟩
    let y (i) := φ (x i)
    have mul (i j) : y i 0 0 * y j 0 0 = φ (x i * x j) 0 0 := by
      rw [map_mul,Matrix.mul_apply,Fin.sum_univ_one]
    refine ⟨fun i => y i 0 0,?_,?_⟩
    · intro i
      rw [mul,show x i * x i = algebraMap F v.range (w i) from Subtype.ext (hs i),φ.commutes]
      rfl
    · intro i j h
      rw [mul,mul,show x i * x j = -(x j * x i) from Subtype.ext (ht _ _ h),map_neg]
      rfl
  · refine ⟨φ ⟨_,hmem i⟩,?_⟩
    change (φ.symm (φ _)).val = _
    rw [φ.symm_apply_apply]

theorem frame_matrix [Nontrivial A] {w : Fin 4 → F} (hw : ∀ i, w i ≠ 0)
    (g : Fin 4 → A) (hs : ∀ i, g i * g i = algebraMap F A (w i))
    (ht : ∀ i j, i ≠ j → g i * g j = -(g j * g i)) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type) (_ : DivisionRing D) (_ : Algebra F D)
      (_ : Module.Finite F D) (ρ : Matrix (Fin n) (Fin n) D →ₐ[F] A),
      finrank F D ≤ 16 ∧ ∀ i, g i ∈ ρ.range := by
  obtain ⟨n,hn,D,div,alg,finite,ρ,bound,_,hg⟩ := frame_matrix_precise hw g hs ht
  exact ⟨n,hn,D,div,alg,finite,ρ,bound,hg⟩

#print axioms frame_matrix
#print axioms frame_simple
end Kap15.H4Coordinates.Cuts.Pencil
end
