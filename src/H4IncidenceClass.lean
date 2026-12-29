import H4SchubertEndpoint

/-! The incidence locus on the original scheme and its complete vector of
Schubert coordinates after splitting. The quotient is tested on 1 ⊗ z. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
open H4.Orthogonal.BigCell H4.Orthogonal.BigCell.Schubert
namespace Kap15.LowFlag.Reduction.SplitGeometry
set_option maxHeartbeats 720000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {Y : Scheme.{0}} {q : Y ⟶ Spec (.of F)}
    {z : Fin 15 → F} (G : SplitGeometry q z)

def locus : Set Y := {y | rationalMember (m:=5) (atResidue q y) (G.rational.quotient y) z}

def center : Y := G.s (G.j (incidencePt 5 G.K))

theorem locus_generic (hs : Function.Surjective G.s) : IsGenericPoint G.center G.locus := by
  rw [isGenericPoint_def]
  ext y
  obtain ⟨w,rfl⟩ := hs y
  change G.s w ∈ closure ({G.center} : Set Y) ↔ w ∈ G.s ⁻¹' G.locus
  rw [locus,G.rational.inverse_image,← specializes_iff_mem_closure,← specializes_iff_mem_closure]
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := Flat.generalizingMap G.s h
    exact (specializes_iff_mem_closure.mpr
      ((G.geometry.incidence t).mpr (G.rational.flags t he))).trans ht
  · exact fun h => h.map G.s.continuous

theorem center_codim : Order.coheight G.center = 8 :=
  (G.geometry.split_point G.s G.rational.flags).1

variable [AlgebraicGeometry.IsNoetherian Y]

theorem locus_cycle (hs : Function.Surjective G.s) :
    components G.locus = Finsupp.single G.center 1 :=
  Flag.components_of_generic (G.locus_generic hs)

theorem locus_coefficient (hs : Function.Surjective G.s) :
    G.c8 (cl 8 (components G.locus)) = 1 := by
  rw [G.locus_cycle hs]
  exact G.incidence_value

open scoped Classical in
theorem locus_coordinates (hs : Function.Surjective G.s) :
    G.schubert.expand (SplitBasis.graded (uniform_of_dimension_formula
      (Low.graded_of_finiteType G.π)) (G.pull (cl 8 (components G.locus)))) =
      Finsupp.single row 1 := by
  rw [G.locus_cycle hs]
  rw [← G.schubert.expand.eq_symm_apply]
  apply Subtype.ext
  rw [G.schubert.basic,rep_row G.geometry (G.schubert.supports row)]
  have h : prime 8 (G.j (incidencePt 5 G.K)) ∈ degree G.W 8 8 := by
    rw [← rep_row G.geometry (G.schubert.supports row),← G.schubert.basic row]
    exact Subtype.property _
  change projectCH _ _ _ (cl 8 (pullCycle G.s (Finsupp.single G.center 1))) = _
  rw [center,(G.geometry.split_point G.s G.rational.flags).2]
  exact projectCH_fix _ h

variable {Q I : Scheme.{0}} [AlgebraicGeometry.IsNoetherian I]
  (p : I ⟶ Q) (r : I ⟶ Y) (x : Q) (hx : IsClosed ({x} : Set Q))
  [IrreducibleSpace (p.fiber x)] [IsClosedImmersion (p.fiberι x ≫ r)]

omit [AlgebraicGeometry.IsNoetherian Y] in
include hx in
theorem flag_coefficient (hs : Function.Surjective G.s)
    (flags : ∀ y, (∃ u : I, p u = x ∧ r u = y) ↔ y ∈ G.locus) :
    G.c8 (cl 8 (Flag.corr p r (Finsupp.single x 1))) = 1 := by
  have him := (genericPoint_spec (p.fiber x)).image (p.fiberι x ≫ r).continuous
  rw [Set.image_univ,(p.fiberι x ≫ r).isClosedEmbedding.isClosed_range.closure_eq] at him
  have he : Set.range (p.fiberι x ≫ r) = G.locus := by
    ext y
    rw [← flags]
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_,(p.range_fiberι x).le ⟨v,rfl⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨v,rfl⟩ := (p.range_fiberι x).ge (show u ∈ p ⁻¹' {x} from hu)
      exact ⟨v,rfl⟩
  rw [he] at him
  rw [Flag.point_cycle p r x hx,him.eq (G.locus_generic hs)]
  exact G.incidence_value

#print axioms locus_coordinates
#print axioms flag_coefficient
end Kap15.LowFlag.Reduction.SplitGeometry
end
