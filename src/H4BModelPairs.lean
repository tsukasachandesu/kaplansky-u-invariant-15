import H4BPairs

/-! # B1　解消した素サイクルのみによる十分条件と、一次項の偶性のもとでの同値性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}
    (u : Terms p) (r : Resolution p) (d : ℤ)

def modelPairs : AddSubgroup (CH P 8 × CH P 8) :=
  AddSubgroup.closure {z |
    (∃ x : P, pointCodim x = d+3 ∧ z =
      ((-2 : ℤ) • prime 8 x,(-2 : ℤ) • (u (r.model x)).1)) ∨
    (∃ y ∈ chow P (d+6), z = (0,(4 : ℤ) • y))}

def ModelTest : Prop := ∀ W : Source p, codim W = d →
  u W - W.degree • u (r.model W.image) ∈ modelPairs u r d

/-- この次数では一次項の差が通常の Chow 群の 2 倍に入ることだけを使う。 -/
def FirstTest : Prop := ∀ W : Source p, codim W = d →
  ∃ y ∈ chow P (d+3), (u W).1 - W.degree • (u (r.model W.image)).1 = (-2 : ℤ) • y

theorem first_of_degree (h : (corrected u).DegreeFormula r d) : FirstTest u r d := by
  intro W hw
  obtain ⟨z,hz,e⟩ := h W hw
  exact ⟨z.1,(reduction u).red_mem (d+3) hz,congrArg (fun t : Carrier P => t.2.1) e.symm⟩

theorem modelPairs_le : modelPairs u r d ≤ pairs u d := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
  · refine AddSubgroup.subset_closure (Or.inl ⟨r.model x,(codim_model r x).trans hx,?_⟩)
    rw [(r.model x).degree_eq_of_birational (r.dim _) (r.birational _),one_smul,r.image]
  · exact AddSubgroup.subset_closure (Or.inr ⟨y,hy,rfl⟩)

theorem degree_of_models (h : ModelTest u r d) : (corrected u).DegreeFormula r d :=
  (degree_iff_pairs u r d).mpr (fun W hw => modelPairs_le u r d (h W hw))

private theorem pair_split {A : Type} [AddCommGroup A] (m : ℤ) (a b c y : A) (e : b - m • c = (-2 : ℤ) • y) :
    ((-2 : ℤ) • (m • a),(-2 : ℤ) • b) =
      m • ((-2 : ℤ) • a,(-2 : ℤ) • c) + (0,(4 : ℤ) • y) := by
  rw [Prod.smul_mk,Prod.mk_add_mk,add_zero,smul_comm (-2 : ℤ) m,
    show b = m • c + (-2 : ℤ) • y by rw [← e]; abel,
    smul_add,smul_comm (-2 : ℤ) m,smul_smul (-2 : ℤ) (-2 : ℤ),show (-2 : ℤ) * -2 = 4 by decide]

theorem pairs_eq_models (f : FirstTest u r (d+3)) : pairs u d = modelPairs u r d := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) (modelPairs_le u r d)
  rintro z (⟨W,hw,rfl⟩ | ⟨y,hy,rfl⟩)
  · obtain ⟨y,hy,e⟩ := f W hw
    rw [show d+3+3 = d+6 by omega] at hy
    rw [pair_split _ _ _ _ _ e]
    refine (modelPairs u r d).add_mem ?_ (AddSubgroup.subset_closure (Or.inr ⟨y,hy,rfl⟩))
    by_cases h : W.degree = 0
    · rw [h]
      have zmem {A : Type} [AddCommGroup A] (D : AddSubgroup A) (a : A) : (0 : ℤ) • a ∈ D := by
        rw [zero_smul]
        exact D.zero_mem
      exact zmem (modelPairs u r d) _
    exact (modelPairs u r d).zsmul_mem
      (AddSubgroup.subset_closure (Or.inl ⟨W.image,(pointCodim_image W h).trans hw,rfl⟩)) _
  · exact AddSubgroup.subset_closure (Or.inr ⟨y,hy,rfl⟩)

theorem degree_iff_models (f : FirstTest u r (d+3)) :
    (corrected u).DegreeFormula r d ↔ ModelTest u r d := by
  rw [degree_iff_pairs,PairTest,ModelTest,pairs_eq_models u r d f]

variable [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P]

/-- 塔の保存に渡す Formula 2。補助条件 FirstTest 5 はこの向きには要らない。 -/
theorem formula_two (h : ModelTest (chernData (Cotangent.models p)).terms r 2) :
    (corrected (chernData (Cotangent.models p)).terms).Formula r 2 :=
  A6.of_degree r 2 (degree_of_models _ r 2 h)

theorem kernel_two_iff (f : FirstTest (chernData (Cotangent.models p)).terms r 5) :
    let u := (chernData (Cotangent.models p)).terms
    ((corrected u).M 2).toAddSubgroup ⊓ (reduction u).red.ker =
      (corrected u).multiples 2 ↔ ModelTest u r 2 :=
  (A6.kernel_iff_degree r 2).trans (degree_iff_models _ r 2 f)

#print axioms first_of_degree
#print axioms formula_two
#print axioms kernel_two_iff
end H4.Stacks433.B
end
