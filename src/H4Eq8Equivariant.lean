import H4Eq8LiftRow
import H4Eq8SegreAction
import H4DeformMultiplicity

/-! # Absolute equivariant immersions survive blowup in any invariant ideal -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Desingularization.Blowup
open H4.LM H4.LM.Segre H4.LM.ProjectiveBaseChange H4.LM.ProjectiveIdeal
namespace H4.LM.Corrected.Pencil.Diagonal
open H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
attribute [local instance] MvPolynomial.gradedAlgebra
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y : Scheme.{0}} {q : X ⟶ Spec (.of k)}
    {σ : X ⟶ X} {τ : Y ⟶ Y} {π : Y ⟶ X} {u : k} {m n : ℕ}

/-- A single absolute immersion, with integer coordinate weights, for the given action. -/
def Embedded (u : k) (q : X ⟶ Spec (.of k)) (σ : X ⟶ X) : Prop :=
  ∃ (m : ℕ) (j : X ⟶ projectiveSpace k m) (w : Idx m → ℤ),
    IsImmersion j ∧ j ≫ₘ projectiveMap k m = q ∧ Acts u w q σ j

theorem Acts.precomp {v : X ⟶ projectiveSpace k m} {w : Idx m → ℤ}
    (h : Acts u w q σ v) (he : τ ≫ₘ π = π ≫ₘ σ) :
    Acts u w (π ≫ₘ q) τ (π ≫ₘ v) := by
  intro T f i a ha
  have e := h (f ≫ₘ π) a (by rw [Category.assoc, ha])
  rw [Category.assoc, Category.assoc] at e
  rw [← Category.assoc τ, he, Category.assoc, e]

theorem Embedded.graph [IsIntegral Y] (h : Embedded u q σ) (hu : u ≠ 0)
    (hs : σ ≫ₘ q = q) (he : τ ≫ₘ π = π ≫ₘ σ) {v : Y ⟶ projectiveSpace k n}
    (hv : v ≫ₘ projectiveMap k n = π ≫ₘ q) {c : Idx n → ℤ}
    (hc : Acts u c (π ≫ₘ q) τ v) (hi : IsImmersion (pullback.lift π v hv.symm)) :
    Embedded u (π ≫ₘ q) τ := by
  obtain ⟨m,j,w,ij,hj,h⟩ := h
  let e : Idx m × Idx n ≃ Idx (m*n+m+n) := Fintype.equivOfCardEq (by simp [Idx]; ring)
  let F := pullback.lift π v hv.symm
  let i := pullback.map q (projectiveMap k n) (projectiveMap k m) (projectiveMap k n)
    j (𝟙 _) (𝟙 _) (by simp [hj]) (by simp)
  have : IsImmersion i := by
    have : MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @IsImmersion :=
      ⟨fun f g _ _ => IsImmersion.comp f g⟩
    exact MorphismProperty.pullbackMap (P := @IsImmersion) ij (show IsImmersion (𝟙 _) by infer_instance)
      hj.symm (Category.id_comp _).symm
  let z := F ≫ₘ i
  have zl : z ≫ₘ left k m n = π ≫ₘ j := by simp [z,F,i,left,pullback.map]
  have zr : z ≫ₘ right k m n = v := by simp [z,F,i,right,pullback.map]
  have zb : z ≫ₘ left k m n ≫ₘ base k m = π ≫ₘ q := by rw [← Category.assoc,zl,Category.assoc,hj]
  have : IsImmersion (morphism k m n e) := immersion k e
  refine ⟨_,z ≫ₘ morphism k m n e,sumWeights e w c,inferInstance,?_,?_⟩
  · rw [Category.assoc, overBase, zb]
  exact acts_segre e w c hu _ _ (by rw [← Category.assoc,he,Category.assoc,hs]) z zb
    (by rw [zl]; exact h.precomp he) (by rw [zr]; exact hc)

/-- The automorphism upstairs is the specified lift, not an unrelated choice.
The centre need not be smooth, reduced, or irreducible. -/
theorem Embedded.blowup [IsIntegral X] [IsIntegral Y] (h : Embedded u q σ)
    (hu : u ≠ 0) (inj : Function.Injective fun a : ℤ => u ^ a)
    (hs : σ ≫ₘ q = q) (he : τ ≫ₘ π = π ≫ₘ σ) {I : X.IdealSheafData}
    (hb : IsBlowupAlongIdealSheaf π I) (hI : I.comap σ = I) (off : genericPoint X ∉ I.support) :
    Embedded u (π ≫ₘ q) τ := by
  obtain ⟨m,j,w,ij,hj,hact⟩ := h
  have := properProjectiveMap k m
  have := Hironaka.isNoetherian_of_locallyOfFiniteType (projectiveMap k m)
  have : TopologicalSpace.NoetherianSpace X := j.isEmbedding.isInducing.noetherianSpace
  have : LocallyOfFiniteType q := by rw [← hj]; infer_instance
  have := Hironaka.isNoetherian_of_locallyOfFiniteType q
  have := Hironaka.isNoetherian_of_isBlowup hb
  have small : (I.support : Set X) ≠ Set.univ := fun e => off (by change genericPoint X ∈ (I.support : Set X); rw [e]; trivial)
  obtain ⟨_,U,hd,_,hi⟩ := isIntegral_and_exists_dense_isIso_restrict _ _ _ _ hb small
  obtain ⟨x,hx⟩ := hd.nonempty
  obtain ⟨y,hy⟩ := (iso_preimage π U _ ((genericPoint_specializes x).mem_open U.isOpen hx)).exists
  have avoid : π (genericPoint Y) ∉ I.support := by
    intro bad
    exact off (hy ▸ ((genericPoint_specializes y).map π.continuous).mem_closed I.support.isClosed bad)
  obtain ⟨E,b,c,hb',hw⟩ := eigen_system hu inj hs hj hact I hI
  obtain ⟨v,hv,hprop⟩ := E.toProjective π hb.1
  have hc : Acts u c (π ≫ₘ q) τ v := acts_of_proportional hu hw hv hprop hs he hb' avoid
  exact Embedded.graph ⟨m,j,w,ij,hj,hact⟩ hu hs he hv hc (hprop.graph_immersion hb hv)

#print axioms Acts.precomp
#print axioms Embedded.graph
#print axioms Embedded.blowup
end H4.LM.Corrected.Pencil.Diagonal
end
