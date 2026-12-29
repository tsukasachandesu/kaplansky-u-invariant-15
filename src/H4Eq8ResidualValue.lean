import H4Eq8Cartier
import H4DeformInfinity
import H4DeformDivisor

/-! # The residual line and the full multiplicity sum in the fixed quotient

Pull the dual of the exceptional ideal line from the possibly singular blowup.
Only the smooth scheme upstairs is used for the value calculation.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka Desingularization.Blowup
open H4.LM H4.LM.LogModel H4.LM.Truncated H4.Stacks433 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

/-- No smoothness of the centre or flatness of the resolution map is needed. -/
theorem residual_line {X Y Z : Scheme.{0}} [IsIntegral X] {π : X ⟶ Y} {K : Y.IdealSheafData}
    (hb : IsBlowupAlongIdealSheaf π K) (u : Z ⟶ X) :
    ∃ (a : Line Z) (s : ∀ z : Z, LocalRing z), a.IsSection s ∧
      ∀ z, stalkIdeal (K.comap (u ≫ₘ π)) z = Ideal.span {s z} := by
  obtain ⟨G⟩ := Exceptional.exists_gens hb.1
  obtain ⟨s,hs,he⟩ := dual_section G
  refine ⟨_,_,section_pull u hs,fun z => ?_⟩
  rw [Scheme.IdealSheafData.comap_comp,stalkIdeal_comap,he,Ideal.map_span,Set.image_singleton]

variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (d : ℤ) (V W : Source p) {I : W.Y.IdealSheafData}

/-- Compare two actual fibre lines. The residual factor need not be prime or reduced. -/
theorem fibre_balance (f : W.Y ⟶ (ambient V).Y) (a b : LogModel.Prime W)
    (hinf : (infinityPrime V).c.i.ker.comap f = a.c.i.ker)
    (hzero : (zeroPrime V).c.i.ker.comap f = b.c.i.ker * I)
    (hn : NonzeroOnComponents I) (c : Line W.Y) {s : ∀ z : W.Y, LocalRing z}
    (hc : c.IsSection s) (he : ∀ z, stalkIdeal I z = Ideal.span {s z}) :
    bareValue d a.c.D = bareValue d b.c.D + lineValue d W c := by
  have off : genericPoint W.Y ∉ I.support := by
    intro h
    apply hn Set.univ (by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
    exact fun z _ => (genericPoint_specializes z).mem_closed I.support.isClosed h
  have unit : IsUnit (s (genericPoint W.Y)) := by
    rw [← Ideal.span_singleton_eq_top,← he,← not_ne_iff,← mem_support_iff_stalkIdeal_ne_top]
    exact off
  have spec : (b.line.tensor c).Equiv (Line.pull f (zeroPrime V).line) := by
    apply equiv_of_span (section_tensor b.isSection hc) (section_pull f (zeroPrime V).isSection)
      (b.nonzero.mul unit)
    intro z
    rw [pull_stalk (M := W) (W := ambient V) f (zeroPrime V) z,hzero,stalkIdeal_mul,prime_stalk,he,
      Ideal.span_singleton_mul_span_singleton]
  rw [← line_prime d W a,← line_prime d W b,← line_tensor,
    line_equiv d W (pull_prime (M := W) (W := ambient V) f (infinityPrime V) a hinf),line_equiv d W spec,
    line_equiv d W (fibre_lines_pull_equiv V f)]

/-- The specified lists, not a new decomposition of the same closed support. -/
theorem residual_sum {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ total V}
    {K : (total V).IdealSheafData} (hb : IsBlowupAlongIdealSheaf π K) (u : W.Y ⟶ X)
    (hn : NonzeroOnComponents (K.comap (u ≫ₘ π)))
    (t : MarkedSeq (W.f ≫ₘ p) (K.comap (u ≫ₘ π)) []) (final : t.finalIdeal = ⊤)
    (L : PrimeLists W t hn) :
    ∃ (c : Line W.Y) (s : ∀ z : W.Y, LocalRing z), c.IsSection s ∧
      (∀ z, stalkIdeal (K.comap (u ≫ₘ π)) z = Ideal.span {s z}) ∧
      lineValue d W c = ∑ i : Fin t.length, ((L.primes i).map fun e => bareValue d e.c.D).sum := by
  obtain ⟨c,s,hc,he⟩ := residual_line hb u
  exact ⟨c,s,hc,he,divisor_sum (A6.intersection (p := p) d).specialization (projective_zero d)
    W t hn L final c hc he⟩

#print axioms residual_line
#print axioms fibre_balance
#print axioms residual_sum
end H4.LM.Corrected.Pencil.Deformation
end
