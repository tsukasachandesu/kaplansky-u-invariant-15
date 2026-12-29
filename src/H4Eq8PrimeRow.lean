import H4Eq8MovingRow
import H4Eq8Principal

/-! # Relative closed rows on the actual exceptional components -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open H4.LM H4.LM.LogModel H4.Stacks433
namespace H4.LM.Corrected.Pencil.Diagonal
open Deformation ImageChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
attribute [local instance] MvPolynomial.gradedAlgebra
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

/-- Data for the parity construction. The field point only has to be generic;
neither a dominant map to the base nor surjectivity on stalks is required. -/
def MixedOver (V D : Source p) (g : D.Y ⟶ V.Y) : Prop :=
  g ≫ₘ V.f = D.f ∧ ∃ (m : ℕ) (j : D.Y ⟶ projectiveSpace k m)
    (e : g ≫ₘ V.f ≫ₘ p = j ≫ₘ projectiveMap k m), IsClosedImmersion (pullback.lift g j e) ∧
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ρ : L →ₐ[k] L) (v : Spec (.of L) ⟶ D.Y),
    (∀ t, v t = genericPoint D.Y) ∧ v ≫ₘ D.f ≫ₘ p = Spec.map (CommRingCat.ofHom (algebraMap k L)) ∧
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ v ≫ₘ g = v ≫ₘ g ∧
    ∃ (a : Fin (m+1) → L) (u : k) (b : Fin (m+1) → ℤ),
      (∀ i, ∀ h : ⊤ ≤ (v ≫ₘ j) ⁻¹ᵁ window k i, a i ≠ 0 ∧
        ∀ l, atPoint (v ≫ₘ j) _ h (ImageChart.ratio k i l) = a l / a i) ∧
      u ≠ 0 ∧ (Function.Injective fun z : ℤ => u ^ z) ∧ Scaled ρ a u b ∧ Mixed a b

theorem relative_closed {V D : Source p} (g : D.Y ⟶ V.Y) (hg : g ≫ₘ V.f = D.f)
    {m : ℕ} (j : D.Y ⟶ projectiveSpace k m) [Mono j]
    (e : g ≫ₘ V.f ≫ₘ p = j ≫ₘ projectiveMap k m) : IsClosedImmersion (pullback.lift g j e) := by
  have : IsProper (g ≫ₘ V.f) := by rw [hg]; infer_instance
  have := IsProper.of_comp g V.f
  have := properProjectiveMap k m
  let i := pullback.lift g j e
  let a := pullback.fst (V.f ≫ₘ p) (projectiveMap k m)
  have : IsProper (i ≫ₘ a) := by rw [show i ≫ₘ a = g from pullback.lift_fst ..]; infer_instance
  exact (IsClosedImmersion.iff_isProper_and_mono i).mpr
    ⟨IsProper.of_comp i a,mono_of_mono_fac (pullback.lift_snd g j e)⟩

/-- The motion is measured on the ambient residue field at the generic point of `E`.
An action on the scheme `E` itself is unnecessary. -/
theorem prime_mixed [CharZero k] {A V : Source p} (E : Prime A) (g : A.Y ⟶ V.Y)
    (hg : g ≫ₘ V.f = A.f) {σ : A.Y ⟶ A.Y} (hs : σ ≫ₘ A.f = A.f)
    (emb : Embedded 2 (A.f ≫ₘ p) σ) {L : Type} [Field L] {f : Spec (.of L) ⟶ A.Y} [Mono f]
    (n : ℕ) (ρ : CommRingCat.of L ⟶ .of L) (v : Spec (.of L) ⟶ E.c.D.Y)
    (gen : ∀ t, v t = genericPoint E.c.D.Y) (he : v ≫ₘ E.c.i = f) :
      Spec.map ρ ≫ₘ f = f ≫ₘ homIter σ n → Spec.map ρ ≫ₘ f ≫ₘ g = f ≫ₘ g →
      (∃ y, ρ y ≠ y) → MixedOver V E.c.D (E.c.i ≫ₘ g) := by
  intro eq fix move
  obtain ⟨m,j,w,ij,hj,ha⟩ := emb
  have := E.c.closed
  have hg' : (E.c.i ≫ₘ g) ≫ₘ V.f = E.c.D.f := by rw [Category.assoc,hg,E.c.overBase]
  have base : (E.c.i ≫ₘ g) ≫ₘ V.f ≫ₘ p = (E.c.i ≫ₘ j) ≫ₘ projectiveMap k m := by
    rw [Category.assoc,← Category.assoc g,hg,Category.assoc E.c.i j,hj]
  let r := f ≫ₘ A.f ≫ₘ p
  let := (Spec.preimage r).hom.toAlgebra
  have er : Spec.map ρ ≫ₘ r = r := by
    unfold r
    rw [← hg,Category.assoc,← Category.assoc f,← Category.assoc _ (f ≫ₘ g),fix]
  obtain ⟨φ,hφ⟩ := linear_motion r ρ er
  have hf : f ≫ₘ A.f ≫ₘ p = Spec.map (CommRingCat.ofHom (algebraMap k L)) :=
    (Spec.map_preimage r).symm
  have hφ' : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ₘ f = f ≫ₘ homIter σ n := by rw [hφ,eq]
  have moving : ∃ y, φ y ≠ y := by
    obtain ⟨y,hy⟩ := move
    exact ⟨y,fun h => hy ((congr($(hφ).hom y)).symm.trans h)⟩
  obtain ⟨i,hi,u,b,hu,inj,sc,mix⟩ := ha.mixed_pivot (f := f) (ρ := φ) (n := n)
    (by rw [← Category.assoc,hs]) hj hf hφ' moving
  refine ⟨hg',m,E.c.i ≫ₘ j,base,relative_closed (D := E.c.D) (V := V) _ hg' _ base,L,inferInstance,
    inferInstance,φ,v,gen,?_,?_,_,u,b,?_,hu,inj,sc,mix⟩
  · rw [← E.c.overBase,Category.assoc,← Category.assoc v,he,hf]
  · rw [hφ,← Category.assoc v,he,fix]
  · rw [← Category.assoc v,he]
    exact fun l hl => ratio_change (f ≫ₘ j) i l hi hl

#print axioms relative_closed
#print axioms prime_mixed
end H4.LM.Corrected.Pencil.Diagonal
end
