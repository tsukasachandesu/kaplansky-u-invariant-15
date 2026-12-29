import H4Coordinates
import SmallPlanes

/-! Brauer classes of odd diagonal forms. Construct the representatives themselves,
then compare them over each field at which a hyperbolic plane splits off. -/
noncomputable section
namespace Kap15.H4Brauer
open CliffordAlgebra QuadraticMap Module PfTenKNEvenCliffordBaseChange
open scoped TensorProduct

variable {F : Type} [Field F] [NeZero (2 : F)] {n : ℕ}

private theorem representationBound {B : Type} [Ring B] [Algebra F B] [Nontrivial B]
    [FiniteDimensional F B] (w : Fin (2*n) → F) (hw : ∀ i, w i ≠ 0)
    (r : CliffordAlgebra (Diag w) →ₐ[F] B) : 2^(2*n) ≤ finrank F B := by
  let v (i : Fin (2*n)) := (Pi.single i 1 : Fin (2*n) → F)
  by_contra! h
  apply Index.no_frame_below_pow (K := F) (A := B) (I := Fin (2*n))
    (by simp) (by simpa using h) w hw
  refine ⟨fun i => r (ι (Diag w) (v i)),?_,?_⟩
  · intro i
    rw [_root_.sq,← map_mul,ι_sq_scalar,AlgHom.commutes]
    simp [Diag,v,weightedSumSquares_apply,Pi.single_apply]
  · intro i j hij
    apply eq_neg_of_add_eq_zero_left
    rw [← map_mul r,← map_mul r,← map_add r,ι_mul_ι_add_swap]
    have hp : polar (Diag w) (v i) (v j) = 0 := by
      simp only [Diag,polar,weightedSumSquares_apply,smul_eq_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = i
      · subst k; simp [v,Pi.single_eq_of_ne hij]
      · simp [v,Pi.single_eq_of_ne hk]
    rw [hp,map_zero,map_zero]

set_option maxHeartbeats 650000 in
/-- In a proper quotient, the 2n anticommuting generators still have nonzero
scalar squares. The dimension bound therefore rules out a nonzero kernel. -/
theorem evenSimple (a : Fin (2*n+1) → F) (ha : ∀ i, a i ≠ 0) :
    IsSimpleRing (OddEven a) := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨hf,hr,_⟩ := Index.cliffordEven_finrank_and_center (n := n) a ha
  let A := OddEven a
  have rank : finrank F A = 2 ^ (2*n) := by
    rw [pow_mul]
    exact hr
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by rw [rank]; positivity)
  let w (i : Fin (2*n)) := -(a 0)⁻¹ * a i.succ
  have hw (i) : w i ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (ha 0))) (ha _)
  let e : A ≃ₐ[F] CliffordAlgebra (Diag w) :=
    removeLine (neg_ne_zero.mpr (inv_ne_zero (ha 0))) (diagonalIsometry a (ha 0))
  change IsSimpleRing A
  apply isSimpleRing_iff_isTwoSided_imp.mpr
  refine ⟨inferInstance,?_⟩
  intro I hI
  by_cases ht : I = ⊤
  · exact Or.inr ht
  left
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr ht
  let π := Ideal.Quotient.mkₐ F I
  have sur : Function.Surjective π.toLinearMap := Ideal.Quotient.mkₐ_surjective F I
  have : Module.Finite F (A ⧸ I) := Module.Finite.of_surjective π.toLinearMap sur
  let r := π.comp e.symm.toAlgHom
  have lower := representationBound w hw r
  have dim : finrank F A = finrank F (A ⧸ I) :=
    (rank.le.trans lower).antisymm (LinearMap.finrank_le_finrank_of_surjective sur)
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur
  apply bot_unique
  intro x hx
  show x = 0
  apply inj
  exact (Ideal.Quotient.eq_zero_iff_mem.mpr hx).trans (map_zero π).symm

/-- A canonical representative with carrier C₀(a), without a supplied CSA. -/
def evenCSA (a : Fin (2*n+1) → F) (ha : ∀ i, a i ≠ 0) : CSA.{0,0} F where
  toAlgCat := AlgCat.of F (OddEven a)
  isSimple := evenSimple a ha
  fin_dim := (Index.cliffordEven_finrank_and_center (n := n) a ha).1
  isCentral := by
    constructor
    intro x hx
    have h := (Index.cliffordEven_finrank_and_center (n := n) a ha).2.2
    obtain ⟨u,hu⟩ := h x (fun y => ((Subalgebra.mem_center_iff.mp hx) y).symm)
    exact ⟨u,hu.symm⟩

def cls (A : CSA.{0,0} F) : BrauerGroup.{0,0} F := Quotient.mk (Brauer.CSA_Setoid F) A

def evenClass (a : Fin (2*n+1) → F) (ha : ∀ i, a i ≠ 0) : BrauerGroup.{0,0} F :=
  cls (evenCSA a ha)

omit [NeZero (2 : F)] in
theorem cls_matrix {m : ℕ} (hm : m ≠ 0) (A B : CSA.{0,0} F)
    (e : A ≃ₐ[F] Matrix (Fin m) (Fin m) B) : cls A = cls B := by
  apply Quotient.sound
  show IsBrauerEquivalent A B
  exact ⟨1,m,one_ne_zero,hm,⟨(e.mapMatrix (m := Fin 1)).trans
    ((Matrix.compAlgEquiv _ _ _ _).trans (Matrix.reindexAlgEquiv F B (finProdFinEquiv.trans (finCongr (one_mul m)))))⟩⟩

/-- One hyperbolic plane, in every odd dimension 2n+3. -/
theorem onePlane {a : Fin (2*(n+1)+1) → F} {c : Fin (2*n+1) → F}
    (ha : ∀ i, a i ≠ 0) (hc : ∀ i, c i ≠ 0) (s : SplitsOne (n := 2*n) a c) :
    evenClass (n := n+1) a ha = evenClass (n := n) c hc := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨e⟩ := s
  exact cls_matrix (m := 2) (by decide) (evenCSA (n := n+1) a ha) (evenCSA c hc)
    ((evenEquivOfIsometry e).trans (diagonalPlane c (hc 0)))

/-- The splitting used in Proposition 9, in the actual Brauer group. -/
theorem threePlanes {a : Fin 15 → F} {c : Fin 9 → F}
    (ha : ∀ i, a i ≠ 0) (hc : ∀ i, c i ≠ 0) (s : SplitsThree (m := 8) a c) :
    evenClass (n := 7) a ha = evenClass (n := 4) c hc := by
  apply Quotient.sound
  exact H4Coordinates.brauer hc s (evenCSA (n := 7) a ha) (evenCSA (n := 4) c hc)
    (AlgEquiv.refl) (AlgEquiv.refl)

/-- Transport a central simple structure to a specified algebra via an isomorphism. -/
private def transport (A : CSA.{0,0} F) {B : Type} [Ring B] [Algebra F B]
    (e : A ≃ₐ[F] B) : CSA.{0,0} F where
  toAlgCat := AlgCat.of F B
  isSimple := IsSimpleRing.of_ringEquiv e.toRingEquiv A.isSimple
  isCentral := Algebra.IsCentral.of_algEquiv F A B e
  fin_dim := Module.Finite.of_surjective e.toLinearMap e.surjective

omit [NeZero (2 : F)] in
private theorem cls_transport (A : CSA.{0,0} F) {B : Type} [Ring B] [Algebra F B]
    (e : A ≃ₐ[F] B) : cls (transport A e) = cls A := by
  symm
  apply Quotient.sound
  show IsBrauerEquivalent A (transport A e)
  exact ⟨1,1,one_ne_zero,one_ne_zero,⟨e.mapMatrix⟩⟩

variable {E : Type} [Field E]

/-- The representative here has carrier E ⊗[F] C₀(a), for the specified embedding. -/
def extendedCSA (p : F →+* E) (a : Fin (2*n+1) → F) (ha : ∀ i, a i ≠ 0) : CSA.{0,0} E :=
  letI : Algebra F E := p.toAlgebra
  letI : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) p.injective
  transport (evenCSA (n := n) (fun i => p (a i)) (fun i => (map_ne_zero p).mpr (ha i)))
    (Index.cliffordEvenBaseChange (E := E) a)

theorem baseChange [NeZero (2 : E)] (p : F →+* E) (a : Fin (2*n+1) → F)
    (ha : ∀ i, a i ≠ 0) :
    cls (extendedCSA p a ha) =
      evenClass (n := n) (fun i => p (a i)) (fun i => (map_ne_zero p).mpr (ha i)) := by
  unfold extendedCSA evenClass
  exact cls_transport _ _

theorem oneOver [NeZero (2 : E)] (p : F →+* E) {a : Fin (2*(n+1)+1) → F}
    {c : Fin (2*n+1) → E} (ha : ∀ i, a i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (s : SplitsOne (n := 2*n) (fun i => p (a i)) c) :
    cls (extendedCSA (n := n+1) p a ha) = evenClass (n := n) c hc :=
  (baseChange (n := n+1) p a ha).trans (onePlane (n := n) _ hc s)

theorem threeOver [NeZero (2 : E)] (p : F →+* E) {a : Fin 15 → F}
    {c : Fin 9 → E} (ha : ∀ i, a i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (s : SplitsThree (m := 8) (fun i => p (a i)) c) :
    cls (extendedCSA (n := 7) p a ha) = evenClass (n := 4) c hc :=
  (baseChange (n := 7) p a ha).trans (threePlanes _ hc s)

/-- At the actual quadric chart, the residual form and its Brauer equality
are constructed together, without assuming a splitting. -/
theorem chartPlane (a : Fin (2*n+3) → F) (ha : ∀ i, a i ≠ 0) :
    letI := chart_field (m := 2*n) a ha
    let K := Chart (m := 2*n) a
    letI : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) (algebraMap F K).injective
    ∃ (c : Fin (2*n+1) → K) (hc : ∀ i, c i ≠ 0),
      SplitsOne (n := 2*n) (fun i => algebraMap F K (a i)) c ∧
      cls (extendedCSA (n := n+1) (algebraMap F K) a ha) = evenClass c hc := by
  have := chart_field (m := 2*n) a ha
  let K := Chart (m := 2*n) a
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) (algebraMap F K).injective
  obtain ⟨c,hc,s⟩ := chart_residual (m := 2*n) a ha
  exact ⟨c,hc,s,oneOver (n := n) (algebraMap F K) ha hc s⟩

#print axioms evenSimple
#print axioms onePlane
#print axioms threePlanes
#print axioms oneOver
#print axioms threeOver
#print axioms chartPlane
end Kap15.H4Brauer
end
