import H4SeedChain
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# 補助変数と自明束の全空間

初段の上三角補助変数と、六列を選んだ後でのベクトルの追加には
mathlib の相対アフィン空間を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15 Matrix
namespace H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.LM H4.LM.Corrected Product Low
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {P X Y Z : Scheme.{0}} {p : P ⟶ Spec (.of K₀)} {D : Planes p}

abbrev Index := {a : I × I // a.1 < a.2}
abbrev Free (P : Scheme.{0}) := 𝔸(Index; P)

def start (P : Scheme.{0}) : Stage (Free P) P where
  π := 𝔸(Index; P) ↘ P
  G := 0
  T := Matrix.of fun i j =>
    if h : i < j then AffineSpace.coord P (⟨(i,j),h⟩ : Index) else if i = j then 1 else 0

theorem entry (f : Z ⟶ Free P) (i j : I) : (start P).upper f i j =
    if h : i < j then f.appTop (AffineSpace.coord P (⟨(i,j),h⟩ : Index))
      else if i = j then 1 else 0 := by
  change f.appTop.hom ((start P).T i j) = _
  simp only [start,Matrix.of_apply]
  split_ifs <;> simp

theorem start_good (D : Planes p) : Good D (start P) 0 := by
  apply Good.zero
  · intro Z f
    constructor
    · intro i j h; simp [entry,h.not_gt,h.ne']
    · intro i; simp [entry]
  · intro Z u t h
    let v : Index → Γ(Z, ⊤) := fun a => t a.val.1 a.val.2
    refine ⟨AffineSpace.homOfVector u v,⟨AffineSpace.homOfVector_over _ _,?_⟩,?_⟩
    · ext i j
      rw [entry]
      rcases lt_trichotomy i j with e | e | e
      · simp [e,v]
      · subst j; simp [h.diag]
      · simp [e.not_gt,e.ne',h.below i j e]
    · rintro f ⟨hf,ht⟩
      refine AffineSpace.hom_ext (hf.trans (AffineSpace.homOfVector_over _ _).symm) ?_
      rintro ⟨⟨i,j⟩,hij⟩
      change i < j at hij
      have he := congrArg (fun m : Mat Γ(Z, ⊤) => m i j) ht
      simpa [entry,hij,v] using he

theorem free_rank (J : Type) [Fintype J] (X : Scheme.{0}) :
    Rank (𝔸(J; X) ↘ X) (Fintype.card J) := by
  intro K _ f
  let e := MvPolynomial.renameEquiv K (Fintype.equivFin J)
  exact ⟨(AffineSpace.isPullback_map (n:=J) f).flip.isoPullback.symm ≪≫
    AffineSpace.SpecIso J (.of K) ≪≫ (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).symm⟩

theorem flat_free (J : Type) (p : X ⟶ Spec (.of K₀)) : Flat (𝔸(J; X) ↘ X) := by
  apply MorphismProperty.of_isPullback (P:=@Flat) (AffineSpace.isPullback_map (n:=J) p)
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Flat) (AffineSpace.SpecIso J (.of K₀)).inv,
    AffineSpace.SpecIso_inv_over]
  exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- 零切断が与える素サイクル上の戻しだけで初段を得る。 -/
theorem start_chain [IsIntegral P] [AlgebraicGeometry.IsNoetherian P]
    [AlgebraicGeometry.IsNoetherian (Free P)] [LocallyOfFiniteType p]
    (D : Planes p) (U Q : Op P) (back : CH (Free P) 0 →+ CH P 0)
    (zero : letI := flat_free Index p
            ∀ x, back ((free_rank Index P).pull (prime 0 x)) = prime 0 x) :
    ∃ ρ, Chain D U Q 0 (start P) ρ := by
  have := flat_free Index p
  let a := free_rank Index P
  exact ⟨_,.start (affinePull (𝔸(Index; P) ↘ P) a.affine
    (graded_of_finiteType ((𝔸(Index; P) ↘ P) ≫ p)) (a.injective back zero)) (start_good D)⟩

#print axioms start_chain
#print axioms start_good
end H4.Generic.Cycles.Diagonal
end
