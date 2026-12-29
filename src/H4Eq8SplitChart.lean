import H4Eq8SplitRow

/-! # Pullback criterion for split rows on the integral image -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}
open Homogeneous
variable {T : Scheme.{0}}

theorem open_generic [IsIntegral Y] [IsIntegral T] (i : Y ⟶ T) [IsOpenImmersion i]
    (z : Y) (h : i z = genericPoint T) : z = genericPoint Y := by
  apply i.isOpenEmbedding.injective
  exact ((genericPoint_specializes (i (genericPoint Y))).antisymm
    (by rw [← h]; exact (genericPoint_specializes z).map i.continuous)).eq ▸ h

theorem split_pullback [IsIntegral T] {a : S ⟶ Spec (.of k)} {f : X ⟶ S}
    {g : X ⟶ projectiveSpace k 1} (h : IsPullback f g a (projectiveMap k 1)) [IsProper f]
    (π : T ⟶ Y) [IsSeparated π] (i : S ⟶ Y) [IsOpenImmersion i] (b : T ⟶ projectiveSpace k n)
    (j : X ⟶ T) (e : j ≫ₘ π = f ≫ₘ i) (η : X) (hj : j η = genericPoint T)
    (pick : Fin 2 → Fin (n+1)) (hs : Homogeneous.Same (fun l => std (j ≫ₘ b) (pick l)) (std g)) :
    IsPullback j f π i := by
  let u := pullback.fst π i
  let q := pullback.snd π i
  let r := pullback.lift j f e
  have eu : r ≫ₘ u = j := pullback.lift_fst ..
  have eq : r ≫ₘ q = f := pullback.lift_snd ..
  have : Nonempty ↥(pullback π i) := ⟨r η⟩
  have := isIntegral_of_isOpenImmersion u
  have hz : r η = genericPoint ↥(pullback π i) := open_generic u _ (by
    rw [← Scheme.Hom.comp_apply,eu,hj])
  have he : Homogeneous.Same (Homogeneous.read r (fun l => std (u ≫ₘ b) (pick l))) (std g) := by
    have w := std_read r (u ≫ₘ b)
    rw [← Category.assoc,eu] at w
    rw [← w] at hs
    exact hs
  have := split_iso h q r eq _ hz (fun l => std_regular (u ≫ₘ b) (pick l)) he
  exact (IsPullback.of_hasPullback π i).of_iso' (asIso r) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simpa using eu) (by simpa using eq) (by simp) (by simp)

theorem SplitRow.chart [IsIntegral X] [IsIntegral T] (R : SplitRow S n)
    {a : Y ⟶ Spec (.of k)} (i : S ⟶ Y) [IsOpenImmersion i] {f : X ⟶ S}
    {g : X ⟶ projectiveSpace k 1} (h : IsPullback f g (i ≫ₘ a) (projectiveMap k 1)) [IsProper f]
    (π : T ⟶ Y) [IsSeparated π] (b : T ⟶ projectiveSpace k n) (e : π ≫ₘ a = b ≫ₘ projectiveMap k n)
    (hc : IsClosedImmersion (pullback.lift π b e))
    (z : Spec (.of L) ⟶ X) (hz : ∀ t, z t = genericPoint X)
    (y : Spec (.of L) ⟶ T) (hy : ∀ t, y t = genericPoint T) (w : z ≫ₘ f ≫ₘ i = y ≫ₘ π)
    (v : Fin 2 → L) (hv : Reads v (z ≫ₘ g))
    (hr : Reads (fun l => atPoint (z ≫ₘ f) ⊤ le_top (R.c l) * v (R.side l)) (y ≫ₘ b)) :
    ∃ j : X ⟶ T, IsPullback j f π i ∧ z ≫ₘ j = y ∧
      Homogeneous.Same (fun l => std (j ≫ₘ b) (R.pick l)) (std g) := by
  obtain ⟨l,el,ez,hs⟩ := R.lines f (i ≫ₘ a) g z v hv (y ≫ₘ b)
    (by rw [Category.assoc,← e,← Category.assoc y,← w,Category.assoc,Category.assoc]) hr
  let d := pullback.lift π b e
  let c := pullback.lift (f ≫ₘ i) l (by rw [Category.assoc,el])
  have t : z ≫ₘ c = y ≫ₘ d := by
    apply pullback.hom_ext <;> simp only [c,d,Category.assoc,pullback.lift_fst,pullback.lift_snd,w,ez]
  obtain ⟨j,ej,hj⟩ := generic_factor d c z (IsLocalRing.closedPoint L) (hz _) y t
  have ef : j ≫ₘ π = f ≫ₘ i := by
    rw [← show d ≫ₘ pullback.fst _ _ = π from pullback.lift_fst ..,← Category.assoc,ej]
    exact pullback.lift_fst ..
  have eb : j ≫ₘ b = l := by
    rw [← show d ≫ₘ pullback.snd _ _ = b from pullback.lift_snd ..,← Category.assoc,ej]
    exact pullback.lift_snd ..
  rw [← eb] at hs
  refine ⟨j,split_pullback h π i b j ef (z (IsLocalRing.closedPoint L)) ?_ R.pick hs,hj,hs⟩
  rw [← Scheme.Hom.comp_apply,hj,hy]

#print axioms open_generic
#print axioms split_pullback
#print axioms SplitRow.chart
end H4.LM.Corrected.Pencil.Diagonal
end
