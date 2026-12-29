import H4IsotropicQuotient
import H4FrameExtension

/-! One quotient on Y, one frame over K. Both are evaluated on the same
residue fields of W via the commutative base change square. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
namespace H4.Orthogonal.BigCell
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {F K : Type} [Field F] [Field K] {Y W : Scheme.{0}}
  {s : W ⟶ Y} {q : Y ⟶ Spec (.of F)} {π : W ⟶ Spec (.of K)} {i : F →+* K}
  (sq : s ≫ₛ q = π ≫ₛ Spec.map (CommRingCat.ofHom i))

include sq in
theorem residue_square (w : W) :
    (s.residueFieldMap w).hom.comp (atResidue q (s w)) = (atResidue π w).comp i := by
  suffices h : Spec.preimage (Y.fromSpecResidueField (s w) ≫ₛ q) ≫ₛ s.residueFieldMap w =
      CommRingCat.ofHom i ≫ₛ Spec.preimage (W.fromSpecResidueField w ≫ₛ π) from
    congrArg (fun f => CommRingCat.Hom.hom f) h
  apply Spec.map_injective
  rw [Spec.map_comp,Spec.map_comp,Spec.map_preimage,Spec.map_preimage,
    ← Category.assoc,Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    Category.assoc,Category.assoc,sq]

variable {a z : Fin 15 → F}
    (P : ∀ y : Y, QuotientAt q 5 15 y)
    (iso : ∀ y, inCoordinates (atResidue q y) a (P y))
    (e : Frame (Diag (i ∘ a)) 5)

def splitFamily : Tautological W 5 15 where
  le := by decide
  q w := Diag (atResidue π w ∘ (i ∘ a))
  frame w := (e.over (atResidue π w)).choose
  quot w := liftQuotient (atResidue q (s w)) (s.residueFieldMap w).hom (P (s w))
  isotropic w := by
    have h := liftQuotient_isotropic (atResidue q (s w)) (s.residueFieldMap w).hom a
      (P (s w)) (iso (s w))
    have he : (s.residueFieldMap w).hom.comp (atResidue q (s w)) ∘ a =
        atResidue π w ∘ (i ∘ a) := by rw [residue_square sq]; rfl
    rwa [he] at h

variable (axis : direction e = i ∘ z)

include axis in
theorem splitFamily_direction (w : W) :
    direction ((splitFamily sq P iso e).frame w) =
      (s.residueFieldMap w).hom.comp (atResidue q (s w)) ∘ z := by
  rw [residue_square sq]
  exact (e.over (atResidue π w)).choose_spec.1.trans (by rw [axis]; rfl)

include axis in
theorem splitFamily_incidence :
    (splitFamily sq P iso e).incident =
      s ⁻¹' {y | rationalMember (m:=5) (atResidue q y) (P y) z} := by
  ext w
  rw [Tautological.incident,Set.mem_ofPred,line_iff,splitFamily_direction sq P iso e axis]
  exact transported_iff (m:=5) _ _ _ _

/-- With the usual chart and closed irreducible degeneracy loci the
rational chart is constructed without assuming any incidence comparison. -/
def splitRational (axis : direction e = i ∘ z)
    {j : affine 5 K ⟶ W} [IsOpenImmersion j]
    (g : (splitFamily sq P iso e).StandardChart j)
    (ci : IsClosed (splitFamily sq P iso e).incident)
    (ii : IsPreirreducible (splitFamily sq P iso e).incident)
    (cs : IsClosed (splitFamily sq P iso e).opposite)
    (io : IsPreirreducible (splitFamily sq P iso e).opposite) :
    RationalChart ((splitFamily sq P iso e).realization j g ci ii cs io) s q z where
  quotient := P
  planes _ := rfl
  axis := splitFamily_direction sq P iso e axis

#print axioms splitFamily_incidence
#print axioms splitRational
end H4.Orthogonal.BigCell
end
