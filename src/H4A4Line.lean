import H4A4Raw

/-! # 局所代表から超平面直線を構成する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

open H4.LM (GermAt RegularUnit)
open H4.LM.Bertini (Values)
open scoped Classical

section
variable {x : X} {s t : Values X}

theorem germ_congr (a : GermAt x s) (U : X.Opens) (hx : x ∈ U)
    (e : ∀ y ∈ U, s y = t y) : GermAt x t := by
  obtain ⟨V,hv,f,hf⟩ := a
  let j := homOfLE (show V ⊓ U ≤ V from inf_le_left)
  refine ⟨V ⊓ U,⟨hv,hx⟩,X.presheaf.map j.op f,fun y hy => ?_⟩
  exact (X.presheaf.germ_res_apply j y hy _).trans ((hf y _).trans (e y hy.2))

theorem germ_descend (u : Y ⟶ X) [IsOpenImmersion u] {y : Y}
    (a : GermAt y (fun z => (u.stalkMap z).hom (s (u z)))) : GermAt (u y) s := by
  obtain ⟨U,hy,f,hf⟩ := a
  refine ⟨u ''ᵁ U,⟨y,hy,rfl⟩,(u.appIso U).inv f,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  apply (asIso (u.stalkMap z)).commRingCatIsoToRingEquiv.injective
  change (u.stalkMap z).hom _ = (u.stalkMap z).hom _
  refine Eq.trans ?_ (hf z hz)
  refine (u.germ_stalkMap_apply (u ''ᵁ U) z (show u z ∈ u ''ᵁ U from ⟨z,hz,rfl⟩)
    ((u.appIso U).inv f)).trans ?_
  have w : (u.appLE (u ''ᵁ U) U (u.preimage_image_eq U).ge) ((u.appIso U).inv f) = f := by
    rw [← u.appIso_hom']
    exact CommRingCat.hom_inv_apply ..
  refine (Y.presheaf.germ_res_apply (homOfLE (u.preimage_image_eq U).ge) z hz _).symm.trans ?_
  exact congrArg (Y.presheaf.germ U z hz).hom w

/-- 分母が一点で単元なら、その主開で割れる。 -/
theorem germ_cancel (a : GermAt x s) (h : IsUnit (s x))
    (b : GermAt x (fun z => s z * t z)) : GermAt x t := by
  obtain ⟨U,hx,f,hf⟩ := a
  let V := X.basicOpen f
  let j := homOfLE (show V ≤ U from X.basicOpen_le f)
  have hv : x ∈ V := (X.mem_basicOpen f x hx).mpr ((hf x hx).symm ▸ h)
  have un : IsUnit (X.presheaf.map j.op f) := X.toRingedSpace.isUnit_res_basicOpen f
  let w := un.unit
  let v : Values X := fun z => if hz : z ∈ V then X.presheaf.germ V z hz (w⁻¹).val else 0
  have vreg : GermAt x v := ⟨V,hv,(w⁻¹).val,fun z hz => by simp only [v,dif_pos hz]⟩
  apply germ_congr (vreg.mul b) V hv
  intro z hz
  have e : X.presheaf.germ V z hz w.val = s z :=
    (X.presheaf.germ_res_apply j z hz f).trans (hf z _)
  dsimp only [v]
  rw [dif_pos hz,← e,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

end

namespace Raw
variable {g : Y ⟶ X} (a : Raw p g)

def Spanning : Prop := ∀ y : Y, ∃ i, g y ∈ domain i ∧ IsUnit (a.value i y)

def Regular (u : H4.LM.Frames Y) (y : Y) : Prop :=
  ∀ i : Test X, g y ∈ domain i → GermAt y (fun z => a.value i z * ((u z)⁻¹).val)

theorem change {u v : H4.LM.Frames Y} {y : Y} (gen : a.Spanning)
    (hu : a.Regular u y) (hv : a.Regular v y) :
    GermAt y (fun z => ((u / v) z).val) := by
  obtain ⟨i,hi,h⟩ := gen y
  apply germ_cancel (hu i hi) (h.mul ((u y)⁻¹).isUnit)
  have e (z : Y) :
      a.value i z * ((u z)⁻¹).val * ((u / v) z).val = a.value i z * ((v z)⁻¹).val := by
    rw [Pi.div_apply,div_eq_mul_inv,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left]
  simp only [e]
  exact hv i hi

theorem to_direction (gen : a.Spanning) (triv : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    ∃ u : H4.LM.Frames Y, ∀ z ∈ U, a.Regular u z) :
    ∃ L : Line Y, ∃ b : Direction p g L, ofDirection b = a := by
  choose U hU u hu using triv
  let L : Line Y := {
    chart := U
    mem := hU
    frame := u
    regular := fun x y z hx hy => by
      refine ⟨a.change gen (hu _ _ hx) (hu _ _ hy),?_⟩
      simp only [Pi.div_apply,inv_div]
      exact a.change gen (hu _ _ hy) (hu _ _ hx) }
  refine ⟨L,⟨a.scalar,fun y => hu y y (hU y) none trivial,a.d,?_,?_⟩,rfl⟩
  · intro O f y hy
    obtain ⟨V,hv,s,hs⟩ := hu y y (hU y) (some ⟨O,f⟩) hy
    let j := homOfLE (show V ⊓ g ⁻¹ᵁ O ≤ V from inf_le_left)
    refine ⟨V ⊓ g ⁻¹ᵁ O,⟨hv,hy⟩,inf_le_right,Y.presheaf.map j.op s,fun z hz => ?_⟩
    rw [Y.presheaf.germ_res_apply j,hs]
    dsimp only
    rw [a.eval f z hz.2]
  · intro y
    obtain ⟨_|⟨O,f⟩,hy,h⟩ := gen y
    · exact Or.inl h
    · rw [a.eval f y hy] at h
      exact Or.inr ⟨O,f,hy,h⟩
end Raw

end H4.Stacks433.Cotangent
end
