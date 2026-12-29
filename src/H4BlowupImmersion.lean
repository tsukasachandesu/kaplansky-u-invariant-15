import H4BlowupMap
import H4Segre
import H4Hironaka
import Desingularization.HironakaResolution.Blowup.BlowupExistence

/-!
# ブローアップの準射影性

標準開での射影座標の比例関係はスキーム論的像に降りる。
像上でも中心の逆像が Cartier なので、ブローアップの普遍性で像からの逆射を得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup
namespace H4.LM.ProjectiveIdeal.Equations
open Segre ProjectiveBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X Y T S : Scheme.{0}} {I : X.IdealSheafData}
  {q : X ⟶ Spec (.of k)} {E : Equations q I}
  {π : Y ⟶ X} {u : Y ⟶ projectiveSpaceOfDim k E.n}
  {i : Fin (E.m+1)} {l : Fin (E.n+1)}

theorem Proportional.nonzero (h : E.Proportional π u)
    (hp : IsBlowupAlongIdealSheaf π I) (g : S ⟶ Y) [IsOpenImmersion g]
    (a : S ⟶ Spec (.of (RingAt k i))) (ha : g ≫ π ≫ E.j = a ≫ chart k i)
    (b : S ⟶ Spec (.of (RingAt k l))) (hb : g ≫ u = b ≫ chart k l) :
    E.val a l ∈ nonZeroDivisors Γ(S, ⊤) := by
  have hc (x : Γ(S, ⊤)) (hx : E.val a l * x = 0) : x = 0 := by
    apply Scheme.OpenCover.ext_elem _ _ S.affineCover
    intro t
    let w := S.affineCover.f t
    have ea : (w ≫ g) ≫ π ≫ E.j = (w ≫ a) ≫ chart k i := by simp only [Category.assoc, ha]
    have eb : (w ≫ g) ≫ u = (w ≫ b) ≫ chart k l := by simp only [Category.assoc, hb]
    have hI : IsLocallyGeneratedByNonZeroDivisor (I.comap ((w ≫ g) ≫ π)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hp.1.comap_of_isOpenImmersion _
    have hr := regular hI _ (E.pivot _ (w ≫ a) (by rw [Category.assoc, ea])
      (w ≫ b) (h _ _ ea _ eb))
    change w.appTop.hom x = w.appTop.hom 0
    rw [map_zero]
    apply (mem_nonZeroDivisors_iff.mp hr).1
    rw [val_comp, ← map_mul, hx, map_zero]
  exact mem_nonZeroDivisors_iff.mpr ⟨hc, fun x hx => hc x ((mul_comm _ _).trans hx)⟩

theorem Proportional.local_immersion (h : E.Proportional π u)
    (hp : IsBlowupAlongIdealSheaf π I) [IsAffine T] (g : S ⟶ Y) [IsOpenImmersion g]
    (f : S ⟶ T) [QuasiCompact f] (p : T ⟶ X) (hw : g ≫ π = f ≫ p)
    (a : T ⟶ Spec (.of (RingAt k i))) (ha : p ≫ E.j = a ≫ chart k i)
    (b : T ⟶ Spec (.of (RingAt k l))) (hb : g ≫ u = (f ≫ b) ≫ chart k l) :
    IsImmersion f := by
  have := isAffine_of_isAffineHom f.imageι
  have hinj : Function.Injective f.toImage.appTop.hom :=
    f.toImage_app_injective ⟨⊤, isAffineOpen_top _⟩
  have ea : g ≫ π ≫ E.j = (f ≫ a) ≫ chart k i := by
    rw [← Category.assoc, hw, Category.assoc, ha, Category.assoc]
  have hr := h.nonzero hp g _ ea _ hb
  have nz : E.val (f.imageι ≫ a) l ∈ nonZeroDivisors Γ(f.image, ⊤) := by
    have hc (x : Γ(f.image,⊤)) (hx : E.val (f.imageι ≫ a) l * x = 0) : x = 0 := by
      apply hinj
      rw [map_zero]
      apply (mem_nonZeroDivisors_iff.mp hr).1
      have hh := congrArg f.toImage.appTop.hom hx
      rw [map_mul, map_zero, ← val_comp, f.toImage_imageι_assoc] at hh
      exact hh
    exact mem_nonZeroDivisors_iff.mpr ⟨hc, fun x hx => hc x ((mul_comm _ _).trans hx)⟩
  have hrel (r : Fin (E.n+1)) :
      E.val (f.imageι ≫ a) r = E.val (f.imageι ≫ a) l * coord (f.imageι ≫ b) r := by
    apply hinj
    rw [map_mul, ← val_comp, ← val_comp, ← coord_comp, f.toImage_imageι_assoc,
      f.toImage_imageι_assoc]
    exact h g _ ea _ hb r
  have hI : IsLocallyGeneratedByNonZeroDivisor (I.comap (f.imageι ≫ p)) := by
    intro x
    exact ⟨⟨⊤, isAffineOpen_top _⟩, _, trivial, nz,
      E.pivot _ (f.imageι ≫ a) (by simp only [Category.assoc, ha]) _ hrel⟩
  obtain ⟨s, hs⟩ := hp.exists_lift _ hI
  have hg : IsLocallyGeneratedByNonZeroDivisor (I.comap (g ≫ π)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact hp.1.comap_of_isOpenImmersion _
  have he : f.toImage ≫ s = g :=
    hp.hom_ext hg (by rw [Category.assoc, hs, f.toImage_imageι_assoc, hw]) rfl
  have : IsImmersion (f.toImage ≫ s) := by rw [he]; infer_instance
  have := IsImmersion.of_comp f.toImage s
  rw [← f.toImage_imageι]
  infer_instance

theorem Proportional.graph_immersion (h : E.Proportional π u)
    (hp : IsBlowupAlongIdealSheaf π I) [TopologicalSpace.NoetherianSpace Y]
    (w : u ≫ base k E.n = π ≫ q) :
    IsImmersion (pullback.lift π u w.symm) := by
  let P := pullback q (base k E.n)
  let p := pullback.fst q (base k E.n)
  let v := pullback.snd q (base k E.n)
  let F := pullback.lift π u w.symm
  have cover (x : P) : ∃ W : P.Opens, x ∈ W ∧ IsAffineOpen W ∧
      ∃ (i : Fin (E.m+1)) (a : W.toScheme ⟶ Spec (.of (RingAt k i)))
        (l : Fin (E.n+1)) (b : W.toScheme ⟶ Spec (.of (RingAt k l))),
        W.ι ≫ p ≫ E.j = a ≫ chart k i ∧ W.ι ≫ v = b ≫ chart k l := by
    obtain ⟨i,z,hz⟩ := (chartOpenCover k E.m).exists_eq ((p ≫ E.j) x)
    obtain ⟨l,t,ht⟩ := (chartOpenCover k E.n).exists_eq (v x)
    have hx : x ∈ (p ≫ E.j) ⁻¹ᵁ (chart k i).opensRange ⊓ v ⁻¹ᵁ (chart k l).opensRange :=
      ⟨⟨z,hz⟩,⟨t,ht⟩⟩
    obtain ⟨W,hW,hxW,hsub⟩ := exists_isAffineOpen_mem_and_subset hx
    let a := IsOpenImmersion.lift (chart k i) (W.ι ≫ p ≫ E.j)
      (by rintro _ ⟨y,rfl⟩; exact (hsub y.2).1)
    let b := IsOpenImmersion.lift (chart k l) (W.ι ≫ v)
      (by rintro _ ⟨y,rfl⟩; exact (hsub y.2).2)
    exact ⟨W,hxW,hW,i,a,l,b,(IsOpenImmersion.lift_fac ..).symm,
      (IsOpenImmersion.lift_fac ..).symm⟩
  choose W hx hW hex using cover
  let 𝒰 := P.openCoverOfIsOpenCover W (by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx x⟩)
  apply IsZariskiLocalAtTarget.of_openCover 𝒰
  intro x
  let t := (W x).ι
  let g := pullback.fst F t
  let f := pullback.snd F t
  have : TopologicalSpace.NoetherianSpace ↥(pullback F t : Scheme.{0}) :=
    g.isOpenEmbedding.isInducing.noetherianSpace
  have : IsAffine (W x).toScheme := hW x
  obtain ⟨i,a,l,b,ha,hb⟩ := hex x
  have hw : g ≫ F = f ≫ t := pullback.condition
  have hπ : F ≫ p = π := pullback.lift_fst ..
  have hu : F ≫ v = u := pullback.lift_snd ..
  refine h.local_immersion hp g f (t ≫ p) ?_ a ?_ b ?_
  · rw [← hπ, ← Category.assoc, hw, Category.assoc]
  · rw [Category.assoc]; exact ha
  · change t ≫ v = _ at hb
    rw [← hu, ← Category.assoc, hw, Category.assoc, hb, Category.assoc]

end H4.LM.ProjectiveIdeal.Equations

namespace H4.LM

set_option backward.isDefEq.respectTransparency false in
/-- 準射影スキームの任意のイデアルに沿うブローアップは準射影的。 -/
theorem blowupPreservesQP (k : Type) [Field k] : BlowupPreservesQP k := by
  intro X Y q π I hp hq
  obtain ⟨E⟩ := ProjectiveIdeal.equations hq I
  obtain ⟨u,hu,h⟩ := E.toProjective π hp.1
  have : AlgebraicGeometry.IsNoetherian X := by
    obtain ⟨m,j,hj,he⟩ := hq
    have := properProjectiveMap k m
    have := Hironaka.isNoetherian_of_locallyOfFiniteType (projectiveMap k m)
    have : TopologicalSpace.NoetherianSpace X := j.isEmbedding.isInducing.noetherianSpace
    have : LocallyOfFiniteType q := by rw [← he]; infer_instance
    exact Hironaka.isNoetherian_of_locallyOfFiniteType q
  have := Hironaka.isNoetherian_of_isBlowup hp
  let F := pullback.lift π u hu.symm
  have : IsImmersion F := h.graph_immersion hp hu
  obtain ⟨d,i,hi,he⟩ := projectiveAmbient_of_qp q hq E.n
  refine ⟨d,F ≫ i,inferInstance,?_⟩
  rw [Category.assoc, he, ← Category.assoc, pullback.lift_fst]

#print axioms blowupPreservesQP
end H4.LM
end
