import ConeChart

/-! Homogenize a possible extra relation on the affine part of the quadric. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial Kap15.Hilbert
variable {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}

theorem clear_front (p : MvPolynomial (Fin (m+1)) F) :
    ∃ d : ℕ, ∃ q : MvPolynomial (Fin (m+3)) F, q.IsHomogeneous d ∧
      ∀ {T : Type} [Field T] [Algebra F T] (z : Fin (m+3) → T), z (Fin.last (m+2)) = 1 →
        aeval z q = aeval (front z) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C c,isHomogeneous_C _ _,?_⟩
    intros
    simp
  | add p r h k =>
    obtain ⟨d,q,hq,h⟩ := h
    obtain ⟨e,s,hs,k⟩ := k
    let i := Fin.last (m+2)
    refine ⟨d+e,q * X i ^ e + X i ^ d * s,?_,?_⟩
    · have hh (n : ℕ) : (X i ^ n : MvPolynomial _ F).IsHomogeneous n := by
        simpa using (isHomogeneous_X F i).pow n
      exact (hq.mul (hh e)).add ((hh d).mul hs)
    intro T _ _ z hz
    change z i = 1 at hz
    rw [map_add,map_mul,map_mul,map_pow,map_pow,aeval_X,hz,h z hz,k z hz,map_add]
    simp
  | mul_X p i h =>
    obtain ⟨d,q,hq,h⟩ := h
    refine ⟨d+1,q * X i.castSucc.castSucc,hq.mul (isHomogeneous_X _ _),?_⟩
    intro T _ _ z hz
    rw [map_mul,map_mul,aeval_X,aeval_X,h z hz]
    rfl

variable {a : Fin (m+3) → F} [Fact (∀ r : ChartFrac F m, r ^ 2 ≠ radicand a + 0*r)]

theorem embed_standard (ha : Aniso a) {y : Fin (m+3) → L} (hy : diagonal a L y = 0)
    (hf : ∀ {d : ℕ} {p : MvPolynomial (Fin (m+3)) F}, p.IsHomogeneous d →
      aeval (standard a) p ≠ 0 → aeval y p ≠ 0) :
    ∃ (φ : Chart a →ₐ[F] L) (c : L), c ≠ 0 ∧ y = c • (φ ∘ standard a) := by
  let i := Fin.last (m+2)
  let c := y i
  have hn : c ≠ 0 := by
    have h := hf (isHomogeneous_X F i) (by rw [aeval_X,standard_last];exact one_ne_zero)
    rw [aeval_X] at h
    exact h
  let z := c⁻¹ • y
  have hl : z i = 1 := inv_mul_cancel₀ hn
  have hz : diagonal a L z = 0 := by
    rw [show z = _ from rfl,QuadraticMap.map_smul,hy,smul_zero]
  have hi : Function.Injective (aeval (R := F) (front z)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    by_contra hn'
    obtain ⟨d,q,hq,h⟩ := clear_front p
    have hnq : aeval (standard a) q ≠ 0 := by
      rw [h _ (standard_last a),eval_standard]
      exact (map_ne_zero_iff _ inc_inj).mpr hn'
    have he : aeval z q = 0 := (h _ hl).trans hp
    rw [show z = _ from rfl,homogeneous_scale hq] at he
    exact (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hn)) (hf hq hnq)) he
  obtain ⟨φ,hφ⟩ := generic_coordinate ha z hl hz hi
  exact ⟨φ,c,hn,by rw [hφ];exact (smul_inv_smul₀ hn y).symm⟩

#print axioms embed_standard
end Kap15.Moving.Cone
end

