import H4Eq10Rows
import H4Eq10Spread
import H4Work10ChernCoordinates
import H4Work17EndpointModel

/-! # 指定点上のファイバーを保った模型への延長 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.LM H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
open Kap15 Kap15.Hilbert H4.Generic.IncidenceChart H4.Work.T10 H4.Work.T10.Family
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
variable {E : Type} [Field E]
attribute [local instance] noethStage stageIntegral

theorem project_square {T V : Scheme.{0}} {u : X ⟶ Y} {v : X ⟶ Z}
    {r : Y ⟶ T} {b : Z ⟶ T} (h : IsPullback u v r b) (j : T ⟶ V) [Mono j] :
    IsPullback u v (r ≫ₘ j) (b ≫ₘ j) := by
  apply IsPullback.mk' (by rw [← Category.assoc,h.w,Category.assoc])
    (fun _ _ _ e e' => h.hom_ext e e')
  intro S t z e
  have hw : t ≫ₘ r = z ≫ₘ b := (cancel_mono j).mp (by simpa only [Category.assoc] using e)
  exact ⟨h.lift _ _ hw,h.lift_fst ..,h.lift_snd ..⟩

open H4.Generic.Cycles.ResidueHeight

theorem origin (f : K₀ →+* k) (e : k →+* E) (b : Spec (.of E) ⟶ projectiveSpace k 15)
    [Flat b.toImage] [IsPreimmersion b.toImage]
    (hb : b ≫ₘ projectiveMap k 15 = Spec.map (CommRingCat.ofHom e))
    (s : Fin 16 → k) (hq : On (b.imageι ≫ₘ projectiveMap k 15) s (std b.imageι))
    (A : Source (proj (e.comp f))) :
    ∃ (W : Source (proj f)) (r : W.Y ⟶ projectiveSpace k 15) (u : A.Y ⟶ W.Y),
      r ≫ₘ projectiveMap k 15 = W.f ≫ₘ proj f ∧ u ≫ₘ W.f = A.f ≫ₘ modelMap f e rfl ∧
      IsPullback u (A.f ≫ₘ proj (e.comp f)) r b ∧ On (W.f ≫ₘ proj f) s (std r) ∧
      W.dim = (tr (Spec.map (CommRingCat.ofHom e))).toNat + A.dim := by
  have := charZero_stage f
  have := Work.T03.image_integral b
  have := properProjectiveMap k 15
  let l := b.imageι ≫ₘ projectiveMap k 15
  have eq : b.toImage ≫ₘ l = Spec.map (CommRingCat.ofHom e) := by
    unfold l; rw [← Category.assoc,Scheme.Hom.toImage_imageι,hb]
  have qp : QuasiProjective l := ⟨15,b.imageι,inferInstance,rfl⟩
  obtain ⟨W,r,u,hr,hu,pb,dim⟩ := extend_source b.toImage l qp (proj f)
    (Work.T17.model_qp f) (proj (e.comp f)) (modelMap f e rfl)
    (by rw [eq]; exact model_square f e rfl) A
  refine ⟨W,r ≫ₘ b.imageι,u,by rw [Category.assoc]; exact hr,hu,?_,?_,by rwa [eq] at dim⟩
  · simpa only [Scheme.Hom.toImage_imageι] using project_square pb b.imageι
  · have hz := hq.read r
    rw [std_read,show r ≫ₘ b.imageι ≫ₘ projectiveMap k 15 = _ from hr] at hz
    exact hz

#print axioms origin
end H4.Stacks433.Eq10
end
