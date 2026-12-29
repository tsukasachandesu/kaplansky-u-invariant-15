import H4EulerSpreadDifferential
import H4EulerSpreadSource

/-! # 平坦な前埋め込みでの局所関数の延長と微分 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Work.T06 Hironaka
variable {ι : Type} {φ : k →+* K} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of K)}
    (d : Y ⟶ X) [IsPreimmersion d] [Flat d]

def back (y : Y) : LocalRing y →+* LocalRing (d y) :=
  letI := stalkIso d y
  (inv (d.stalkMap y)).hom

theorem back_map (y : Y) (a : LocalRing (d y)) : back d y (d.stalkMap y a) = a := by
  have := stalkIso d y
  change inv (d.stalkMap y) (d.stalkMap y a) = a
  rw [← CommRingCat.comp_apply,IsIso.hom_inv_id]
  rfl

theorem map_back (y : Y) (a : LocalRing y) : d.stalkMap y (back d y a) = a := by
  have := stalkIso d y
  change d.stalkMap y (inv (d.stalkMap y) a) = a
  rw [← CommRingCat.comp_apply,IsIso.inv_hom_id]
  rfl

theorem back_germ (y : Y) (U : X.Opens) (h : d y ∈ U) (a : Γ(X,U)) :
    back d y (Y.presheaf.germ (d ⁻¹ᵁ U) y h (d.app U a)) =
      X.presheaf.germ U (d y) h a := by
  rw [← d.germ_stalkMap_apply U y h a,back_map]

theorem extend_germ (U : Y.Opens) (a : Γ(Y,U)) (y : Y) (h : y ∈ U) :
    ∃ (W : X.Opens) (b : Γ(X,W)) (V : Y.Opens) (_ : y ∈ V) (e : V ≤ U)
      (l : V ≤ d ⁻¹ᵁ W), ∀ z (hz : z ∈ V),
        back d z (Y.presheaf.germ U z (e hz) a) = X.presheaf.germ W (d z) (l hz) b := by
  obtain ⟨W,hw,b,hb⟩ := X.presheaf.exists_germ_eq (back d y (Y.presheaf.germ U y h a))
  have eq : Y.presheaf.germ U y h a = Y.presheaf.germ (d ⁻¹ᵁ W) y hw (d.app W b) := by
    rw [← d.germ_stalkMap_apply W y hw b,hb,map_back]
  obtain ⟨V,hv,i,j,e⟩ := Y.presheaf.germ_eq y h hw a _ eq
  refine ⟨W,b,V,hv,leOfHom i,leOfHom j,fun z hz => ?_⟩
  have hl := congrArg (Y.presheaf.germ V z hz).hom e
  change Y.presheaf.germ V z hz _ = Y.presheaf.germ V z hz _ at hl
  rw [Y.presheaf.germ_res_apply,Y.presheaf.germ_res_apply] at hl
  rw [hl,back_germ]

variable (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))

include base in
theorem back_scalar (y : Y) (x : k) :
    back d y (stalkAlgebraMap K q y (φ x)) = stalkAlgebraMap k p (d y) x := by
  have h := DFunLike.congr_fun (Cotangent.stalk_square base y) x
  change d.stalkMap y (stalkAlgebraMap k p (d y) x) = stalkAlgebraMap K q y (φ x) at h
  rw [← h,back_map]

theorem back_comp (g : T ⟶ Y) (t : T) (v : LocalRing (g t)) :
    (g ≫ₘ d).stalkMap t (back d (g t) v) = g.stalkMap t v := by
  rw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply]
  exact congrArg (g.stalkMap t).hom (map_back d (g t) v)

#print axioms extend_germ
#print axioms back_scalar

end H4.Stacks433.EulerGeometry.Spread
end
