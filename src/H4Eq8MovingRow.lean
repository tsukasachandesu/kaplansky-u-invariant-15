import H4Eq8Equivariant
import H4Eq8Mixed
import H4Eq8Window
import H4DeformWeights

/-! # A moving residue field forces two different weights in the actual projective row -/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.LM H4.LM.Segre H4.LM.ProjectiveBaseChange
namespace H4.LM.Corrected.Pencil.Diagonal
open Deformation ImageChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
attribute [local instance] MvPolynomial.gradedAlgebra
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {X : Scheme.{0}} {m : ℕ} {i : Fin (m+1)}
    {q : X ⟶ Spec (.of k)} {σ : X ⟶ X} {v : X ⟶ projectiveSpace k m}
    {w : Fin (m+1) → ℤ} {f : Spec (.of L) ⟶ X} {n : ℕ}

theorem linear_motion (r : Spec (.of L) ⟶ Spec (.of k)) (ρ : CommRingCat.of L ⟶ .of L)
    (h : Spec.map ρ ≫ₘ r = r) :
    letI := (Spec.preimage r).hom.toAlgebra
    ∃ φ : L →ₐ[k] L, CommRingCat.ofHom φ.toRingHom = ρ := by
  let := (Spec.preimage r).hom.toAlgebra
  have e : Spec.preimage r ≫ₘ ρ = Spec.preimage r := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_preimage,h]
  exact ⟨{ ρ.hom with commutes' := fun x => congr($(e).hom x) }, rfl⟩

variable [Algebra k L] {ρ : L →ₐ[k] L}

def fieldRow (a : Spec (.of L) ⟶ Spec (.of (RingAt k i))) (l : Fin (m+1)) : L :=
  (Scheme.ΓSpecIso (.of L)).hom.hom (coord a l)

theorem moved_entry [Mono f] [Mono v] (hv : v ≫ₘ projectiveMap k m = q)
    (fix : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ f ≫ₘ q = f ≫ₘ q)
    (move : ∃ y, ρ y ≠ y) {a : Spec (.of L) ⟶ Spec (.of (RingAt k i))}
    (ha : f ≫ₘ v = a ≫ₘ chart k i) : ∃ l, ρ (fieldRow a l) ≠ fieldRow a l := by
  by_contra! all
  let b := CommRingCat.ofHom ρ.toRingHom
  have ea : Spec.map b ≫ₘ a = a := by
    apply chart_ext
    · rw [Category.assoc, ← Category.assoc a, ← ha, Category.assoc, hv]
      exact fix
    intro l
    rw [coord_comp]
    apply (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv.injective
    change ((Spec.map b).appTop ≫ₘ (Scheme.ΓSpecIso _).hom).hom (coord a l) = _
    rw [Scheme.ΓSpecIso_naturality]
    exact all l
  have eb : b = 𝟙 _ := by
    rw [← Spec.map_inj,Spec.map_id,← cancel_mono f,← cancel_mono v,Category.id_comp,
      Category.assoc,ha,← Category.assoc,ea]
  obtain ⟨y,hy⟩ := move
  exact hy congr($(eb).hom y)

theorem Acts.scaled_row [CharZero k] (h : Acts 2 w q σ v) (hs : σ ≫ₘ q = q)
    (hf : f ≫ₘ q = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (he : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ f = f ≫ₘ homIter σ n)
    {a : Spec (.of L) ⟶ Spec (.of (RingAt k i))} (ha : f ≫ₘ v = a ≫ₘ chart k i) :
    Scaled ρ (fieldRow a) 2 (fun l => (w l - w i) * (n : ℤ)) := by
  intro l
  obtain ⟨b,hb,c⟩ := h.iterate hs f a ha n
  let d := CommRingCat.ofHom ρ.toRingHom
  have eq : Spec.map d ≫ₘ a = b := by
    apply (cancel_mono (chart k i)).mp
    rw [Category.assoc,← ha,← Category.assoc,he,hb]
  have act : ρ (fieldRow a l) = fieldRow b l := by
    rw [← eq,fieldRow,fieldRow,coord_comp]
    change _ = ((Spec.map d).appTop ≫ₘ (Scheme.ΓSpecIso _).hom).hom (coord a l)
    rw [Scheme.ΓSpecIso_naturality]; rfl
  have val (z : k) : (Scheme.ΓSpecIso (.of L)).hom.hom (read (f ≫ₘ q) z) = algebraMap k L z := by
    rw [hf,Segre.read]
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ₘ (Spec.map (CommRingCat.ofHom (algebraMap k L))).appTop ≫ₘ
      (Scheme.ΓSpecIso (.of L)).hom).hom z = _
    rw [Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]; rfl
  rw [act,fieldRow,c,map_mul,val,Algebra.smul_def,zpow_mul,zpow_natCast]
  rfl

theorem Acts.mixed_pivot [CharZero k] [Mono v] [Mono f] (h : Acts 2 w q σ v)
    (hs : σ ≫ₘ q = q) (hv : v ≫ₘ projectiveMap k m = q)
    (hf : f ≫ₘ q = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (he : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ f = f ≫ₘ homIter σ n)
    (move : ∃ y, ρ y ≠ y) :
    ∃ (i : Fin (m+1)) (hi : ⊤ ≤ (f ≫ₘ v) ⁻¹ᵁ window k i),
      let p := fun l => atPoint (f ≫ₘ v) _ hi (ImageChart.ratio k i l)
      ∃ (u : k) (b : Fin (m+1) → ℤ), u ≠ 0 ∧ (Function.Injective fun z : ℤ => u ^ z) ∧
        Scaled ρ p u b ∧ Mixed p b := by
  obtain ⟨i,a,ha⟩ := point_chart (f ≫ₘ v)
  have fix : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ f ≫ₘ q = f ≫ₘ q := by
    rw [← Category.assoc,he,Category.assoc,homIter_over q hs]
  obtain ⟨j,hj⟩ := moved_entry hv fix move ha
  have scale := h.scaled_row hs hf he ha
  have nz : fieldRow a j ≠ 0 := fun e => hj (by rw [e,map_zero])
  have diff : (w j - w i) * (n : ℤ) ≠ 0 := by
    intro e
    apply hj
    simpa only [e,zpow_zero,one_smul] using scale j
  have hi : fieldRow a i ≠ 0 := by simp [fieldRow]
  have H := scale.mixed two_ne_zero Parity.powers_two hi nz (by simp) diff
  rw [ha]
  have hi' : ⊤ ≤ (a ≫ₘ chart k i) ⁻¹ᵁ window k i := by
    rw [Scheme.Hom.comp_preimage,window,Scheme.Hom.image_top_eq_opensRange,
      Scheme.Hom.preimage_opensRange,Scheme.Hom.preimage_top]
  refine ⟨i,hi',?_⟩
  have eq : (fun l => atPoint (a ≫ₘ chart k i) _ hi' (ImageChart.ratio k i l)) = fieldRow a :=
    funext fun l => congrArg (Scheme.ΓSpecIso (.of L)).hom.hom (ratio_read a hi' l)
  exact eq.symm ▸ H

#print axioms linear_motion
#print axioms moved_entry
#print axioms Acts.scaled_row
#print axioms Acts.mixed_pivot
end H4.LM.Corrected.Pencil.Diagonal
end
