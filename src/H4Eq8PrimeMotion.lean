import H4Eq8Self
import H4Eq8Moving
import H4DeformMultiplicity

/-! # Motion of every exceptional prime of the actual principalization tower

Work over the fixed base `T`, with an auxiliary parameter in `S`. Its special value
is `z`. The input ideal can have arbitrary multiplicities; the output is indexed by
the unfiltered prime lists, and uses the residue field of the ambient point.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.LM.LogModel H4.Stacks433 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {P S T : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (V : Source p) {I : V.Y.IdealSheafData} (s : MarkedSeq (V.f ≫ₘ p) I [])
    (hn : NonzeroOnComponents I)

/-- Use the isomorphism off the input support once, then project down to any level. -/
theorem level_generic (i : ℕ) (hi : i ≤ s.length) :
    s.structMap i (genericPoint (level V s hn i hi).Y) = genericPoint V.Y := by
  have off : genericPoint V.Y ∉ I.support := by
    intro h
    apply hn Set.univ (by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
    exact fun z _ => (genericPoint_specializes z).mem_closed I.support.isClosed h
  have := iso_off V s
  obtain ⟨y, hy⟩ := (iso_preimage s.topMap I.support.compl _ off).exists
  have hi' := (level_geometry V s hn i hi).1
  have sp := (genericPoint_specializes (s.down hi y)).map (s.structMap i).continuous
  rw [← Scheme.Hom.comp_apply, s.structMap_down hi, ← BlowupSeq.topMap_eq_structMap, hy] at sp
  exact (sp.antisymm (genericPoint_specializes _)).eq

variable (L : PrimeLists V s hn) (i : Fin s.length) (e : StepPrime V s hn i)

include L in
/-- Every listed component, including those on old boundaries, lies over the input support. -/
theorem prime_over_input (he : e ∈ L.primes i) (x : e.c.D.Y) :
    s.structMap (i.val+1) (e.c.i x) ∈ I.support := by
  obtain ⟨C, -, hr⟩ := L.component i e he
  have hm : e.c.i x ∈ (s.exceptional i.val).subschemeι '' C := by
    rw [← hr]; exact Set.mem_range_self _
  obtain ⟨y, -, hy⟩ := hm
  have hx : e.c.i x ∈ (s.exceptional i.val).support := by
    have mem : e.c.i x ∈ Set.range (s.exceptional i.val).subschemeι := ⟨y,hy⟩
    rw [Scheme.IdealSheafData.range_subschemeι] at mem
    exact mem
  rw [s.exceptional_eq] at hx
  obtain ⟨D, eq, -⟩ := total_factor V s i.val i.isLt.le
  rw [BlowupSeq.structMap_succ, Scheme.Hom.comp_apply]
  apply Scheme.IdealSheafData.mem_support_comap.mp
  rw [eq]
  exact Scheme.IdealSheafData.support_antitone ((Scheme.IdealSheafData.mul_le_left _ _).trans
    (s.ideal_vanishes i.val i.isLt)) (Scheme.IdealSheafData.mem_support_comap.mp hx)

include L in
/-- The power stabilizes the ambient point where the exceptional factor is measured. -/
theorem prime_period {σ : V.Y ⟶ V.Y} (l : TowerLift σ s.toBlowupSeq) (he : e ∈ L.primes i) :
    let x := e.c.i (genericPoint e.c.D.Y)
    ∃ n : ℕ, 0 < n ∧ (l.map (i.val+1) i.isLt)^[n] x = x := by
  obtain ⟨C, hC, hr⟩ := L.component i e he
  have : AlgebraicGeometry.IsNoetherian (s.obj (i.val+1)) :=
    source_noetherian p (level V s hn _ i.isLt)
  have : NoetherianSpace (s.exceptional i.val).subscheme :=
    (s.exceptional i.val).subschemeι.isClosedEmbedding.toIsEmbedding.toIsInducing.noetherianSpace
  have := l.iso (i.val+1) i.isLt
  exact component_periodic (s.exceptional i.val) _ (l.exceptional i.val i.isLt) e.c.i hC hr

/-- Local principalness at a listed prime follows from the actual equation of the cut. -/
theorem prime_maximal {W : Source p} (b : Prime W) :
    let x := b.c.i (genericPoint b.c.D.Y)
    IsLocalRing.maximalIdeal (LocalRing x) = Ideal.span {b.sectionValue x} := by
  intro x
  have := b.c.closed
  exact (IsLocalRing.ker_eq_maximalIdeal (K := b.c.D.Y.functionField) _
    (b.c.i.stalkMap_surjective (genericPoint b.c.D.Y))).symm.trans (b.inside x _ (b.mem x))

variable [CharZero k]

include L in
/-- The field, the compatible power and the positive-weight eigenvector are outputs.
Only the geometry on the initial source, not a separate hypothesis on each prime, is used. -/
theorem prime_motion {σ : V.Y ⟶ V.Y} (l : TowerLift σ s.toBlowupSeq) (he : e ∈ L.primes i)
    (g : V.Y ⟶ T) (hg : σ ≫ₘ g = g) (d : V.Y ⟶ S) (τ : S ⟶ S) (hd : σ ≫ₘ d = d ≫ₘ τ)
    (drop : ∀ y ∈ I.support, g y ≠ g (genericPoint V.Y))
    {z : S} (hz : τ z = z) (zero : ∀ y ∈ I.support, d y = z)
    (a : S.presheaf.stalk z) (ha : ¬IsUnit a) (scale : fixedStalk hz a = 2 * a)
    (sp : d (genericPoint V.Y) ⤳ z) (hu : IsUnit (S.presheaf.stalkSpecializes sp a)) :
    let W := level V s hn (i.val+1) i.isLt
    let x := e.c.i (genericPoint e.c.D.Y)
    let j := W.Y.fromSpecResidueField x
    let q := s.structMap (i.val+1) ≫ₘ g
    let f := l.map (i.val+1) i.isLt
    ∃ (n : ℕ) (ρ : W.Y.residueField x ⟶ W.Y.residueField x), 0 < n ∧ IsIso ρ ∧
      Spec.map ρ ≫ₘ j = j ≫ₘ homIter f n ∧ Spec.map ρ ≫ₘ j ≫ₘ q = j ≫ₘ q ∧
      ∃ (m : ℕ) (y : W.Y.residueField x), 0 < m ∧ y ≠ 0 ∧ ρ y = 2 ^ m * y ∧ ρ y ≠ y := by
  intro W x j q f
  let r := s.structMap (i.val+1)
  obtain ⟨n, pos, fix⟩ := prime_period V s hn L i e l he
  have hr : f ≫ₘ r = r ≫ₘ σ := (l.square (i.val+1) i.isLt).w
  have hq : f ≫ₘ q = q := by
    change f ≫ₘ r ≫ₘ g = _
    rw [← Category.assoc, hr, Category.assoc, hg]
  have hd' : f ≫ₘ r ≫ₘ d = (r ≫ₘ d) ≫ₘ τ := by
    rw [← Category.assoc, hr, Category.assoc, hd, Category.assoc]
  have hmem : r x ∈ I.support := prime_over_input V s hn L i e he _
  have gen : r (genericPoint W.Y) = genericPoint V.Y := level_generic V s hn _ i.isLt
  have hdrop : q x ≠ q (genericPoint W.Y) := by
    change g (r x) ≠ g (r (genericPoint W.Y))
    rw [gen]; exact drop _ hmem
  have gen' : (r ≫ₘ d) (genericPoint W.Y) = d (genericPoint V.Y) := congrArg d gen
  have sp' : (r ≫ₘ d) (genericPoint W.Y) ⤳ z := by rw [gen']; exact sp
  have hu' : IsUnit (S.presheaf.stalkSpecializes sp' a) := by
    revert sp'; rw [gen']; intro _; exact hu
  have := source_noetherian p W
  have hf : IsIso f := l.iso (i.val+1) i.isLt
  have : CharZero (W.Y.residueField x) := charZero_of_injective_ringHom
    (Spec.preimage (j ≫ₘ W.f ≫ₘ p)).hom.injective
  obtain ⟨ρ, hi, hρ⟩ := periodic_motion (X := W.Y) (x := x) f q hq (r ≫ₘ d) τ hd' hdrop
    (prime_maximal e) n pos fix hz (zero _ hmem) a ha scale sp' hu'
  exact ⟨n, ρ, pos, hi, hρ⟩

#print axioms level_generic
#print axioms prime_over_input
#print axioms prime_period
#print axioms prime_maximal
#print axioms prime_motion

end H4.LM.Corrected.Pencil.Deformation
end
