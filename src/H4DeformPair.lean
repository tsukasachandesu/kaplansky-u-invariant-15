import H4DeformLines
import H4EulerChern

/-! # The two strict transforms as decorated primes over the original base -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Hironaka TopologicalSpace
open H4.LM H4.LM.LogModel Desingularization.Blowup
open H4.Stacks433.EulerGeometry (pull_identity)
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {U V M : Source p}

/-- For an irreducible smooth divisor the single piece has the full ideal,
not just the same closed support. -/
theorem prime_of_irreducible (I : M.Y.IdealSheafData) (hd : IsSmoothDivisor (M.f ≫ p) I)
    [IrreducibleSpace I.subscheme] : ∃ d : Prime M, d.c.i.ker = I := by
  obtain ⟨d,hr,_⟩ := IAS.one_piece (W := M) I hd Set.univ
    (by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
  rw [Set.image_univ] at hr
  let i := d.c.i
  let j := I.subschemeι
  have := d.c.closed
  have := hd.2
  have := isReduced_of_smooth (I.subschemeι ≫ M.f ≫ p)
  have : Surjective (pullback.fst i j) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst, ← hr]
    exact Set.eq_univ_of_forall fun x => Set.mem_range_self x
  have : Surjective (pullback.snd i j) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_snd, hr]
    exact Set.eq_univ_of_forall fun x => Set.mem_range_self x
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst i j)
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i j)
  refine ⟨d, ?_⟩
  change i.ker = I
  rw [← Scheme.Hom.ker_comp_of_isIso (pullback.fst i j) i, pullback.condition,
    Scheme.Hom.ker_comp_of_isIso, I.ker_subschemeι]

private theorem prime_of_iso (I : M.Y.IdealSheafData) (hd : IsSmoothDivisor (M.f ≫ p) I)
    (f : U.Y ≅ I.subscheme) : ∃ (d : Prime M) (e : U.Y ≅ d.c.D.Y),
      d.c.i.ker = I ∧ (e.hom ≫ d.c.i) = (f.hom ≫ I.subschemeι) := by
  have := Function.Surjective.irreducibleSpace f.hom.continuous f.hom.surjective
  obtain ⟨d,hd⟩ := prime_of_irreducible (M := M) I hd
  have := d.c.closed
  have h : d.c.i.ker = I.subschemeι.ker := hd.trans I.ker_subschemeι.symm
  have := IsClosedImmersion.isIso_lift _ _ h
  refine ⟨d, f ≪≫ asIso (IsClosedImmersion.lift _ _ h.le), hd, ?_⟩
  rw [Iso.trans_hom, asIso_hom, Category.assoc, IsClosedImmersion.lift_fac]

private theorem map_refl {X : Scheme.{0}} (ls : List (Line X)) :
    List.Forall₂ Line.Equiv ls ls := by
  induction ls with
  | nil => exact .nil
  | cons l _ ih => exact .cons (Line.Equiv.refl l) ih

private theorem map_twice {X Y Z : Scheme.{0}} (i : X ⟶ Y) (f : Y ⟶ Z) (ls : List (Line Z)) :
    (ls.map (Line.pull f)).map (Line.pull i) = ls.map (Line.pull (i ≫ f)) := by
  rw [List.map_map]
  exact List.map_congr_left fun l _ => (Line.pull_comp i f l).symm

private theorem map_id {X : Scheme.{0}} (ls : List (Line X)) :
    ls.map (Line.pull (𝟙 X)) = ls := by
  rw [show Line.pull (𝟙 X) = id from funext pull_identity, List.map_id]

private theorem same_over (q : M.Y ⟶ V.Y) (hq : (q ≫ V.f) = M.f)
    (d : Prime M) (g : U.Y ⟶ V.Y) (hg : (g ≫ V.f) = U.f) (e : U.Y ≅ d.c.D.Y)
    (he : (e.hom ≫ d.c.i ≫ q) = g) (ls : List (Line V.Y)) :
    Same p ⟨U,ls.map (Line.pull g)⟩
      ⟨d.c.D,(ls.map (Line.pull q)).map (Line.pull d.c.i)⟩ := by
  refine ⟨e, ?_, ?_⟩
  · change (e.hom ≫ d.c.D.f) = U.f
    rw [← d.c.overBase, ← hq, ← Category.assoc d.c.i, ← Category.assoc, he, hg]
  · dsimp only
    rw [map_twice, map_twice, Category.assoc, he]
    exact map_refl _

theorem same_head (M : Source p) (a b : Line M.Y) (t : List (Line M.Y))
    (h : a.Equiv b) : Same p ⟨M,a :: t⟩ ⟨M,b :: t⟩ := by
  refine ⟨Iso.refl _, Category.id_comp _, ?_⟩
  dsimp only [Iso.refl]
  rw [map_id]
  exact .cons h (map_refl _)

variable [CharZero k] {D J : V.Y.IdealSheafData} {π : M.Y ⟶ total V}

/-- Both fibres use the very same list pulled back along the projection to `V`.
The ideal formula is retained for use with several exceptional components. -/
theorem strict_pair (g : U.Y ⟶ V.Y) (hg : (g ≫ V.f) = U.f)
    (hb : WeakFactorisation.IsBlowup g J) (hc : WeakFactorisation.IsSNCCentre D J)
    (hπ : IsBlowupAlongIdealSheaf π (centreIdeal V J)) (hover : (π ≫ (ambient V).f) = M.f)
    (ls : List (Line V.Y)) :
    let t := ls.map (Line.pull (π ≫ down V))
    ∃ a b : Prime M,
      Same p ⟨V,ls⟩ ⟨a.c.D,t.map (Line.pull a.c.i)⟩ ∧
      Same p ⟨U,ls.map (Line.pull g)⟩ ⟨b.c.D,t.map (Line.pull b.c.i)⟩ ∧
      (infinitySection V).ker.comap π = a.c.i.ker ∧
      (zeroSection V).ker.comap π = b.c.i.ker * exceptionalIdeal π (centreIdeal V J) ∧
      ∀ e : Prime M, e.c.i.ker = exceptionalIdeal π (centreIdeal V J) →
        Same p ⟨M,a.line :: t⟩ ⟨M,b.line.tensor e.line :: t⟩ := by
  intro t
  obtain ⟨r,hr⟩ := infinity_strictTransform_iso V J hπ
  obtain ⟨s,hs⟩ := zero_strictTransform_iso V J hπ (g := g) hb
  obtain ⟨a,i,ha,hi⟩ := prime_of_iso (M := M) (U := V) _
    (infinity_strict_smooth V (M := M) hπ hover) r
  obtain ⟨b,j,hb,hj⟩ := prime_of_iso (M := M) (U := U) _
    (zero_strict_smooth V (M := M) hc hπ hover) s
  have hq : ((π ≫ down V) ≫ V.f) = M.f := by rw [Category.assoc]; exact hover
  have hA := (infinity_total_transform V J (M := M) π).trans ha.symm
  have hB := zero_total_transform V (M := M) hc hπ
  rw [← hb] at hB
  refine ⟨a,b,?_,?_,hA,hB,?_⟩
  · have h := same_over (M := M) (U := V) (V := V) _ hq a (𝟙 V.Y) (Category.id_comp _) i
      (by rw [← Category.assoc, hi, ← Category.assoc,
        Category.assoc _ _ π, hr, infinitySection_down]) ls
    rw [map_id] at h
    exact h
  · apply same_over (M := M) (U := U) (V := V) _ hq b g hg j
    rw [← Category.assoc, hj, ← Category.assoc,
      Category.assoc _ _ π, hs, Category.assoc, zeroSection_down, Category.comp_id]
  · intro e he
    rw [← he] at hB
    exact same_head M _ _ t ((pull_prime (W := ambient V) (M := M) π (infinityPrime V) a hA).trans
      ((fibre_lines_pull_equiv V π).symm.trans
        (pull_prime_mul (W := ambient V) (M := M) π (zeroPrime V) b e hB).symm))

#check @strict_pair
#print axioms strict_pair
end H4.LM.Corrected.Pencil.Deformation
