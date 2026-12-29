import H4DeformSection

/-! # Closed graph comparison with the blowup of a homogeneous base ideal -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.LM.LogModel H4.Stacks433 H4.Work.T06 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {X Y : Scheme.{0}} {K : Type} [Field K]

theorem graph_iso {S : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (i : X ⟶ S) (j : Y ⟶ S) [IsClosedImmersion i] [IsClosedImmersion j]
    (x : Spec (.of K) ⟶ X) (y : Spec (.of K) ⟶ Y) (η : Spec (.of K))
    (hx : x η = genericPoint X) (hy : y η = genericPoint Y) (e : x ≫ₘ i = y ≫ₘ j) :
    ∃ a : X ≅ Y, a.hom ≫ₘ j = i := by
  obtain ⟨a,ha,-⟩ := generic_factor j i x η hx y e
  obtain ⟨b,hb,-⟩ := generic_factor i j y η hy x e.symm
  exact ⟨⟨a,b,by rw [← cancel_mono i,Category.assoc,hb,ha,Category.id_comp],
    by rw [← cancel_mono j,Category.assoc,ha,hb,Category.id_comp]⟩,ha⟩

theorem graph_closed (q : X ⟶ Spec (.of k)) (f : Y ⟶ X) [IsProper f]
    {n : ℕ} (u : Y ⟶ projectiveSpace k n) (w : f ≫ₘ q = u ≫ₘ projectiveMap k n)
    (hi : IsImmersion (pullback.lift f u w)) : IsClosedImmersion (pullback.lift f u w) := by
  have := properProjectiveMap k n
  let i := pullback.lift f u w
  let a := pullback.fst q (projectiveMap k n)
  have : IsProper (i ≫ₘ a) := by rw [show i ≫ₘ a = f from pullback.lift_fst ..]; infer_instance
  have := IsProper.of_comp i a
  exact IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range

/-- Compare the two closed graphs. No smoothness of the resulting centre is asserted. -/
theorem graph_blowup (A T : Source p) (f : A.Y ⟶ T.Y) (hf : f ≫ₘ T.f = A.f)
    (x : Spec (.of K) ⟶ T.Y) [SurjectiveOnStalks x] (y : Spec (.of K) ⟶ A.Y)
    (η : Spec (.of K)) (hx : x η = genericPoint T.Y) (hy : y η = genericPoint A.Y)
    (he : y ≫ₘ f = x) :
    ∃ I : T.Y.IdealSheafData, genericPoint T.Y ∉ I.support ∧ IsBlowupAlongIdealSheaf f I := by
  let q := T.f ≫ₘ p
  have := isNoetherian_of_locallyOfFiniteType q
  have : IsProper (f ≫ₘ T.f) := by rw [hf]; infer_instance
  have := IsProper.of_comp f T.f
  obtain ⟨n,j,hj,w⟩ := A.qp
  have w' : f ≫ₘ q = j ≫ₘ projectiveMap k n := by
    unfold q
    rw [w,← Category.assoc,hf]
  have wv : (y ≫ₘ j) ≫ₘ projectiveMap k n = x ≫ₘ q := by
    rw [Category.assoc,← w',← Category.assoc,he]
  obtain ⟨I,off,hh⟩ := projective_center q T.qp x _ wv
  have ho : genericPoint T.Y ∉ I.support := hx ▸ off η
  obtain ⟨B,g,hg⟩ := exists_isBlowupAlongIdealSheaf T.Y I
  have := isNoetherian_of_isBlowup hg
  have := isProper_of_isBlowupAlongIdealSheaf hg
  have : IsIntegral B := (isIntegral_and_exists_dense_isIso_restrict _ _ _ _ hg (by
    intro h
    exact ho (show genericPoint T.Y ∈ (I.support : Set T.Y) by rw [h]; trivial))).1
  have := blowupIsIsoOffCenter _ _ _ _ hg
  obtain ⟨z,ez,hz⟩ := lift_generic g I.support.compl x off η hx
  obtain ⟨u,hu,hv,hi⟩ := hh g hg.1
  let i := pullback.lift f j w'
  let l := pullback.lift g u hu.symm
  have : IsImmersion i := by
    have : IsImmersion (i ≫ₘ pullback.snd q (projectiveMap k n)) := by
      unfold i
      rw [pullback.lift_snd]
      infer_instance
    exact IsImmersion.of_comp i (pullback.snd q (projectiveMap k n))
  have : IsClosedImmersion i := graph_closed q f j w' this
  have : IsClosedImmersion l := graph_closed q g u hu.symm (hi hg _)
  have ew : y ≫ₘ i = z ≫ₘ l := by
    unfold i l
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,Category.assoc,pullback.lift_fst,he,ez]
    · rw [Category.assoc,pullback.lift_snd,Category.assoc,pullback.lift_snd,hv z ez]
  obtain ⟨a,ha⟩ := graph_iso i l y z η hy hz ew
  have e : a.hom ≫ₘ g = f := by
    have el : l ≫ₘ pullback.fst q (projectiveMap k n) = g := pullback.lift_fst ..
    rw [← el,← Category.assoc,ha]
    exact pullback.lift_fst ..
  exact ⟨I,ho,e ▸ hg.iso_hom_comp a⟩

#print axioms graph_iso
#print axioms graph_blowup
end H4.LM.Corrected.Pencil.Deformation
end
