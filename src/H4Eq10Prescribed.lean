import H4Eq10Fiber
import H4Work10CoordinatesSplit

/-! # 体変更で解消をやり直さず、指定点上の源そのものを得る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.LM H4.Stacks433.Homogeneous
open Kap15 Kap15.Hilbert H4.Generic.IncidenceChart H4.Work.T10 H4.Work.T10.Family
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
variable {E : Type} [Field E]
variable {K : Type} [Field K] (f : K₀ →+* k) (e : k →+* E) (g : E →+* K)

theorem map_comp :
    modelMap (e.comp f) g rfl ≫ₘ modelMap f e rfl = modelMap f (g.comp e) rfl := by
  apply pullback.hom_ext
  · change _ ≫ₘ proj f = _ ≫ₘ proj f
    rw [Category.assoc,map_proj,← Category.assoc,map_proj,Category.assoc,← Spec.map_comp,map_proj]
    rfl
  · change _ ≫ₘ forget f = _ ≫ₘ forget f
    rw [Category.assoc,map_forget,map_forget,map_forget]
    rfl

theorem prescribed (b : Spec (.of E) ⟶ projectiveSpace k 15)
    (hb : b ≫ₘ projectiveMap k 15 = Spec.map (CommRingCat.ofHom e))
    (v : Fin 16 → E) (hv : Same (std b) (constant (𝟙 _) v))
    (W : Source (proj f)) (A : Source (proj (e.comp f)))
    (r : W.Y ⟶ projectiveSpace k 15) (u : A.Y ⟶ W.Y)
    (hr : r ≫ₘ projectiveMap k 15 = W.f ≫ₘ proj f) (hu : u ≫ₘ W.f = A.f ≫ₘ modelMap f e rfl)
    (pb : IsPullback u (A.f ≫ₘ proj (e.comp f)) r b)
    (Y : Source (proj ((g.comp e).comp f))) (B : Source (proj (g.comp (e.comp f))))
    (j : Y.Y ⟶ W.Y) (a : B.Y ⟶ A.Y)
    (hy : IsPullback j Y.f W.f (modelMap f (g.comp e) rfl))
    (ha : IsPullback a B.f A.f (modelMap (e.comp f) g rfl)) :
    ∃ i : B.Y ⟶ Y.Y, Mono i ∧ i ≫ₘ Y.f = B.f ∧
      PointFiber (Y.f ≫ₘ proj ((g.comp e).comp f)) (Homogeneous.read j (std r))
        (fun l => g (v l)) i := by
  have sw := hy.paste_vert (model_square f (g.comp e) rfl)
  have sa := ha.paste_vert (model_square (e.comp f) g rfl)
  have hw : (a ≫ₘ u) ≫ₘ W.f = B.f ≫ₘ modelMap f (g.comp e) rfl := by
    rw [Category.assoc,hu,ha.w_assoc,map_comp]
  let i := hy.lift _ _ hw
  have hi : i ≫ₘ Y.f = B.f := hy.lift_snd ..
  have hi' : i ≫ₘ Y.f ≫ₘ proj ((g.comp e).comp f) = B.f ≫ₘ proj (g.comp (e.comp f)) := by
    rw [← Category.assoc,hi]; rfl
  obtain ⟨hm,he⟩ := fiber_equation sw (sa.paste_horiz pb) (hy.lift_fst _ _ hw) hi'
  refine ⟨i,hm,hi,?_⟩
  intro T z
  rw [he z,← Homogeneous.read_comp, std_read]
  rw [← Category.assoc z j,← Category.assoc z (Y.f ≫ₘ proj ((g.comp e).comp f))]
  apply projective_equal _ _ _ hv
  simp only [Category.assoc,hr,hb]
  rw [sw.w,← Spec.map_comp]
  rfl

#print axioms prescribed
end H4.Stacks433.Eq10
end
