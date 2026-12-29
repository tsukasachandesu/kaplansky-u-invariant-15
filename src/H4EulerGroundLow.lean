import H4EulerPolarRank
import H4EulerGroundCorrection
import H4EulerFiveResidues

/-!
# C8　実際の商作用の一次と二次

各高次作用の像が 2 倍であることだけを利用する。Chow 群上の
半分を加法的に選ぶことも、作用素を 2 で割ることも必要ない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.LM.BaseChange
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground.Split
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000

attribute [local instance] noethStage stageIntegral rootsChar
open H4.Stacks433.Two.Euler

section
variable {X : Scheme.{0}} (a : ℕ → AddMonoid.End (CH X 8))

theorem products_of_even (he : ∀ i, 2 ≤ i → ∀ x, ∃ y, a i x = (2 : ℤ) • y) :
    EvenProducts a := by
  have two (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) : 2 * a i * a j = 0 := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨u,hu⟩ := he j hj x
    obtain ⟨v,hv⟩ := he i hi u
    change (2 : ℤ) • a i (a j x) = 0
    rw [hu,map_zsmul,hv,← mul_smul,← mul_smul,show (2:ℤ)*2*2=8 by decide,multiple_zero]
  refine ⟨?_,two,?_⟩
  · intro i hi
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,hy⟩ := he i hi x
    change (4 : ℤ) • a i x = 0
    rw [hy,← mul_smul,show (4:ℤ)*2=8 by decide,multiple_zero]
  · apply AddMonoidHom.ext
    intro x
    obtain ⟨y,hy⟩ := he 2 le_rfl x
    have z : (2 : ℤ) • a 2 (a 2 y) = 0 :=
      DFunLike.congr_fun (two 2 2 le_rfl le_rfl) y
    change a 2 (a 2 (a 2 (a 2 x))) = 0
    rw [hy,map_zsmul,map_zsmul,z,map_zero]

end

variable {F : Type} [Field F] (f : K₀ →+* F)

theorem q₈_eq : q₈ f = quotientAt f 8 := by
  have := charZero_stage f
  rfl

theorem q₈_even (h : ∀ i, 2 ≤ i → q f i = 0)
    (i : ℕ) (hi : 2 ≤ i) (x : CH (model f) 8) :
    ∃ y, q₈ f i x = (2 : ℤ) • y := by
  obtain ⟨z,rfl⟩ := reduce_surjective 8 x
  have e : reduce 2 (Q f i z) = 0 := by rw [q_reduce,h i hi,AddMonoidHom.zero_apply]
  obtain ⟨y,hy⟩ := (reduce_exact 2 _).mp e
  exact ⟨reduce 8 y,by rw [← q₈_reduce,hy,map_zsmul]⟩

theorem precision (h : ∀ i, 2 ≤ i → q f i = 0) : LowTerms (q₈ f) := by
  apply low_terms
  · rw [q₈_eq,quotientAt_unit]
  · rw [q₈_eq]
    exact quotientAt_commute f 8
  · exact products_of_even _ (q₈_even f h)
  · rw [q₈_eq]
    exact orthogonal_four f 8

theorem split_precision : LowTerms (q₈ ((Family.inclusion f).comp f)) :=
  precision _ (split_high f)

theorem closed_precision [IsAlgClosed F] : LowTerms (q₈ f) :=
  precision f (closed_high f)

#print axioms products_of_even
#print axioms split_precision
#print axioms closed_precision

private theorem components {b : Frame.Op (model f)}
    (e : letI := charZero_stage f
         b = A3.act (Family.proj f) 0 (A4.segreSeries (bundle f) (hyperplane f) 5)) (i : ℕ) :
    letI := charZero_stage f
    let u : Operators (B.canonical (Family.proj f)) b := by
      rw [e]
      exact projective_operators _ _ (atlas f)
    u.linear i = Work.T06.linear (sectionOp f (5+i)) ∧
      u.quadratic i = Work.T06.quadratic (sectionOp f (5+i)) := by
  have := charZero_stage f
  change b = A3.act (Family.proj f) 0 (A4.segreSeries (bundle f) (hyperplane f) 5) at e
  subst b
  exact ⟨rfl,rfl⟩

theorem field_parts (i : ℕ) :
    letI := charZero_stage f
    (field_operators f).linear i = firstPolynomial (q₈ f) i ∧
      (field_operators f).quadratic i = secondPolynomial 5 (q₈ f) i := by
  have := charZero_stage f
  have e := components f (quotient_action f) i
  exact ⟨e.1.trans (cuts_linear _ _ (atlas f) (Cotangent.models _) i),
    e.2.trans (cuts_quadratic _ _ (atlas f) (Cotangent.models _) i)⟩

theorem field_op (i : ℕ) :
    letI := charZero_stage f
    (field_operators f).op i = sectionOp f (5+i) := by
  have := charZero_stage f
  have e := components f (quotient_action f) i
  unfold Operators.op
  rw [show (field_operators f).linear i = _ from e.1,
    show (field_operators f).quadratic i = _ from e.2]
  exact Work.T06.coefficients _ (Q f i) (cuts_shift (bundle f) (hyperplane f)
    (chernData (Cotangent.models _)) (5+i)) (field_head f i)

theorem field_formula (i : ℕ) :
    sectionOp f (5+i) =
      Truncated.multiply (Q f i) (firstPolynomial (q₈ f) i) (secondPolynomial 5 (q₈ f) i) := by
  have := charZero_stage f
  rw [← field_op,Operators.op,(field_parts f i).1,(field_parts f i).2]

#print axioms field_op
#print axioms field_parts
#print axioms field_formula

end H4.Stacks433.Two.Ground.Split
end
