import H4DeformFour

/-! # Values in the fixed correction quotient

Keep one degree throughout the construction. In particular the integral
cut retains its prescribed field point even when its value is zero for
degree reasons.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open H4.LM H4.LM.LogModel H4.LM.Truncated H4.Stacks433 H4.Stacks433.A3
open H4.Generic.Cycles H4.Work.T06
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (d : ℤ) (V : Source p)

abbrev Residue (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] (d : ℤ) :=
  Carrier P ⧸ (corrected (B.canonical p)).multiples d

def readValue (w : Decorated p) : Residue p d :=
  val (A6.intersection (p := p) d).specialization w

abbrev bareValue (V : Source p) := readValue d ⟨V,[]⟩
abbrev lineValue (V : Source p) (l : Line V.Y) := readValue d ⟨V,[l]⟩

theorem readValue_eq (w : Decorated p) : readValue d w =
    QuotientAddGroup.mk (integral (A6.charts (p := p)) d w) := by
  let H := A6.intersection (p := p) d
  exact (system p).lift_gen _ H.additive w

theorem bareValue_eq : bareValue d V = QuotientAddGroup.mk
    (if Corrected.codim V = d then (corrected (B.canonical p)).gen V else 0) :=
  (A6.intersection (p := p) d).specialization.bare V

theorem projective_zero (w : Decorated p) (hw : B.ParityPencil.Projective w) :
    readValue d w = 0 := by
  rw [readValue_eq]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (B.ParityPencil.Projective.multiples hw d)

theorem value_chain {x y : Decorated p} (h : Chain {w | B.ParityPencil.Projective w} x y) :
    readValue d x = readValue d y :=
  invariant (A6.intersection (p := p) d).specialization (projective_zero d) h

omit [CompactSpace P] in
theorem eight_zero (z : Residue p d) : (8 : ℤ) • z = 0 := by
  induction z using QuotientAddGroup.induction_on with
  | H w =>
    rw [← QuotientAddGroup.mk_zsmul]
    have e : (8 : ℤ) • w = 0 := by
      exact Prod.ext (multiple_zero 8 _) (Prod.ext (multiple_zero 8 _) (multiple_zero 8 _))
    rw [e,QuotientAddGroup.mk_zero]

theorem wrong_degree (w : Decorated p) (h : Corrected.codim w.1 + w.2.length ≠ d) :
    readValue d w = 0 := by
  rw [readValue_eq]
  change QuotientAddGroup.mk ((raw (chernData (Cotangent.models p)) w.1).act d w.2) = 0
  rw [act_eq, if_neg h, QuotientAddGroup.mk_zero]

omit [CompactSpace P] in
theorem doubled_zero (S : Set (Residue p d)) (step : ∀ x ∈ S, ∃ y ∈ S, x = (2 : ℤ) • y)
    (x : Residue p d) (hx : x ∈ S) : x = 0 := by
  obtain ⟨a,ha,rfl⟩ := step x hx
  obtain ⟨b,hb,rfl⟩ := step a ha
  obtain ⟨c,_,rfl⟩ := step b hb
  rw [smul_smul,smul_smul]
  exact eight_zero d c

theorem line_equiv {a b : Line V.Y} (e : a.Equiv b) : lineValue d V a = lineValue d V b :=
  value_chain d (.rel _ _ (.iso (same_head V a b [] e)))

theorem line_tensor (a b : Line V.Y) :
    lineValue d V (Line.tensor a b) = lineValue d V a + lineValue d V b := by
  let F := (A6.intersection (p := p) d).specialization
  exact (congrArg F.apply ((system p).gen_additive.law (Y := V) a b [])).trans (map_add _ _ _)

theorem line_twist (a b : Line V.Y) (n : ℕ) :
    lineValue d V (twist a b n) = lineValue d V a + n • lineValue d V b := by
  induction n with
  | zero => simp [twist]
  | succ n ih => rw [twist,line_tensor,ih,succ_nsmul,add_assoc]

theorem line_prime (e : LogModel.Prime V) : lineValue d V e.line = bareValue d e.c.D :=
  value_chain d (.rel _ _ (.sectionCut [] e.cut))

theorem projective_pull {Z : Source p} (g : V.Y ⟶ Z.Y) (e : g ≫ₘ Z.f = V.f) (h : Line V.Y)
    {n : ℕ} (c : Fiber.Charts (Z.f ≫ₘ p) g (frames h) n) (hn : 0 < n) (ls : List (Line Z.Y)) :
    readValue d ⟨V,ls.map (Line.pull g)⟩ = 0 :=
  projective_zero d _ (B.ParityPencil.Projective.of_over g e h c hn ls)

theorem bundle_cut {Z : Source p} (g : V.Y ⟶ Z.Y) (e : g ≫ₘ Z.f = V.f) (h : Line V.Y)
    {n : ℕ} (c : Fiber.Charts (Z.f ≫ₘ p) g (frames h) n) (hn : 0 < n)
    (a : Line Z.Y) (b : LogModel.Prime V) (m : ℕ) {l : Line V.Y}
    (he : l.Equiv (twist (Line.pull g a) b.line m)) :
    lineValue d V l = m • bareValue d b.c.D := by
  have vanish : lineValue d V (Line.pull g a) = 0 := projective_pull d V g e h c hn [a]
  rw [line_equiv d V he,line_twist,vanish,zero_add,line_prime]

theorem degree_of_values (r : Resolution p)
    (h : ∀ W : Source p, Corrected.codim W = d →
      bareValue d W = W.degree • bareValue d (r.model W.image)) :
    (corrected (B.canonical p)).DegreeFormula r d := by
  intro W hw
  have e := h W hw
  rw [bareValue_eq, bareValue_eq, if_pos hw] at e
  apply (QuotientAddGroup.eq_zero_iff _).mp
  rw [QuotientAddGroup.mk_sub,QuotientAddGroup.mk_zsmul,sub_eq_zero]
  by_cases hz : W.degree = 0
  · simpa only [hz,zero_smul] using e
  rw [if_pos ((codim_model r W.image).trans ((pointCodim_image W hz).trans hw))] at e
  exact e

variable {L : Type} [Field L]

/-- Lift the given field point, not just the canonical residue field point. -/
theorem lift_point {X Y : Scheme.{0}} (f : X ⟶ Y) (a : X) (y : Spec (.of L) ⟶ Y)
    [SurjectiveOnStalks y] (ht : f a = y (IsLocalRing.closedPoint L))
    (e : Function.Bijective (f.residueFieldMap a).hom) :
    ∃ v : Spec (.of L) ⟶ X, SurjectiveOnStalks v ∧ (∀ s, v s = a) ∧ v ≫ₘ f = y := by
  obtain ⟨b,_,hb,eb⟩ := inverse_point f a _ ht e
  let u := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo y))
  have hu : (u ≫ₘ b) ≫ₘ f = y := by
    rw [Category.assoc,eb]
    exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L Y y
  have : SurjectiveOnStalks ((u ≫ₘ b) ≫ₘ f) := by rw [hu]; infer_instance
  exact ⟨_,SurjectiveOnStalks.of_comp _ f,fun s => hb (u s),hu⟩

/-- The same smooth model works in every degree. No comparison theorem for
arbitrary pairs of birational models is used. -/
theorem integral_value {I : V.Y.IdealSheafData} [IsIntegral I.subscheme]
    (hn : NonzeroOnComponents I) (a : Line V.Y) {u : ∀ z : V.Y, LocalRing z}
    (hu : a.IsSection u) (he : ∀ z, stalkIdeal I z = Ideal.span {u z})
    (y : Spec (.of L) ⟶ I.subscheme) [SurjectiveOnStalks y]
    (hy : y (IsLocalRing.closedPoint L) = genericPoint I.subscheme) :
    ∃ (A : Source p) (x : Spec (.of L) ⟶ A.Y), SurjectiveOnStalks x ∧
      (∀ s, x s = genericPoint A.Y) ∧ x ≫ₘ A.f = y ≫ₘ I.subschemeι ≫ₘ V.f ∧
      bareValue d A = lineValue d V a := by
  obtain ⟨A,r,γ,ha,hr,_,hη,hb,hγ⟩ := integral_divisor V hn a hu he
  obtain ⟨x,hx,ex,eq⟩ := lift_point r _ y (hη.trans hy.symm) hb
  refine ⟨A,x,hx,ex,?_,?_⟩
  · rw [← hr,← Category.assoc,eq]
  by_cases h : Corrected.codim V + 1 = d
  · subst d
    rw [bareValue_eq,if_pos ha]
    unfold lineValue
    rw [readValue_eq]
    symm
    rw [← sub_eq_zero,← QuotientAddGroup.mk_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨γ.val,γ.property,hγ.symm⟩
  · have h' : Corrected.codim A ≠ d := ha ▸ h
    rw [bareValue_eq,if_neg h',QuotientAddGroup.mk_zero]
    exact (wrong_degree d ⟨V,[a]⟩ (by simpa using h)).symm

#print axioms readValue_eq
#print axioms bareValue_eq
#print axioms projective_zero
#print axioms value_chain
#print axioms doubled_zero
#print axioms wrong_degree
#print axioms bundle_cut
#print axioms degree_of_values
#print axioms lift_point
#print axioms integral_value
end H4.LM.Corrected.Pencil.Deformation
end
