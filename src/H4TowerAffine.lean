import H4TowerQuadratic
import H4TowerOpen
import H4Work10CoordinatesFlag
import H4FlagMomentSplit

/-! # 直前の体に戻る余次元 2 の類

二つの一般ファイバーの比較を、実際の対角模型上で行う。
試験には X₀ ≠ 0 の一つのアフィン二次超曲面を用いる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15 Kap15.LowFlag
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.IncidenceChart
open H4.LM H4.LM.BaseChange H4Coordinates H4Coordinates.Cuts QuadricCycle.Chart
open H4.Work.T10 H4.Work.T10.Family
namespace H4.Tower
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000

attribute [local instance] noethStage H4.Work.T09.Direct.integral_model
variable {F : Type} [Field F] (f : K₀ →+* F) {n : ℕ}
    (a : Fin (n+8) → F) (ha : ∀ i, a i ≠ 0)

abbrev parameter := eta (model f) ≫ₛ proj f

abbrev testScheme := firstAffine (extForm a (parameter f))

include ha in
theorem twice_test (m : ℤ) (x : degree (testScheme f a) m 2) :
    (2 : ℤ) • x.val = 0 := by
  let := (Spec.preimage (parameter f)).hom.toAlgebra
  have := charZero_stage f
  have : CharZero (model f).functionField := charZero_of_injective_algebraMap
    (algebraMap F (model f).functionField).injective
  exact Pencil.first_double _ (ext_ne a (parameter f) ha) m x.val x.property

include ha in
theorem chart_covers [IsIntegral (projective a)] (x : fiber (proj f) (projectBase a))
    (hx : pullback.snd (parameter f) (projectBase a) x = genericPoint (projective a)) :
    x ∈ Set.range (firstChart a (parameter f)) := by
  have := charZero_stage f
  rw [firstChart_range,hx]
  obtain ⟨t,ht⟩ := first_nonempty a ha
  exact (genericPoint_specializes t).mem_open (firstOpen a).isOpen ht

local notation "Q" => Chart (m:=n+5) a
local notation "σ" => algebraMap F Q

section

variable [Fact (∀ t : ChartFrac F (n+5), t^2 ≠ radicand (m:=n+5) a + 0*t)]
    [IsIntegral (projective a)]

include ha in
theorem affine_test (m : ℤ) (y : degree (model ((σ).comp f)) m 2) :
    ∃ z : degree (testScheme f a) m 2, ∀ k : ℤ, k • z.val = 0 →
      ∃ x : degree (model f) m 2, baseRes f σ m x.val = k • y.val := by
  have := charZero_stage f
  have : GeometricallyIntegral (proj f) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (toBase f) Gr.groundMap).flip Gr.geometric_ground
  have := projectBase_geometricallyIntegral a ha
  have := LowFlag.proper a
  have := Diagonal.noeth (pullback.fst (proj f) (projectBase a) ≫ₛ proj f)
  have := Diagonal.noeth (pullback.fst (parameter f) (projectBase a))
  let j := pullback.snd (eta (projective a) ≫ₛ projectBase a) (proj f)
  let b := nextBase (m:=n+5) a ha (proj f)
  have pb : IsPullback j b (proj f) (Spec.map (CommRingCat.ofHom σ)) :=
    nextBase_pullback (m:=n+5) a ha (proj f)
  have : LocallyOfFiniteType b := MorphismProperty.of_isPullback pb inferInstance
  have : QuasiCompact b := MorphismProperty.of_isPullback pb inferInstance
  have := Diagonal.noeth b
  obtain ⟨e,he,hf⟩ := model_iso (f:=f) (g:=σ) pb
  let d := Flag.conditions_of_geometricallyReduced (pullback.fst (proj f) (projectBase a))
  let g := Low.graded_of_finiteType (pullback.fst (proj f) (projectBase a) ≫ₛ proj f)
  let y' : degree (fiber (projectBase a) (proj f)) m 2 :=
    ⟨(chowIso e m).symm y.val,Low.iso_degree e.symm m 2 y.property⟩
  obtain ⟨z,hz⟩ := Low.test_on_open (proj f) (projectBase a) d g
    (fun i _ _ => hyperplane_generated (m:=n+5) (by omega) a ha (i ≫ₛ proj f))
    (firstChart a (parameter f)) (chart_covers f a ha) y'
  refine ⟨z,?_⟩
  intro k hk
  obtain ⟨x,hx⟩ := hz k hk
  refine ⟨x,(chowIso e m).symm.injective ?_⟩
  rw [map_zsmul]
  change _ = (k • y' : degree _ m 2).val
  rw [← hx]
  change (chowIso e m).symm (baseRes f σ m x.val) = Low.changeBase (proj f) (projectBase a) d m x.val
  have comm : e.hom ≫ₛ modelMap f σ rfl = j := by
    apply pullback.hom_ext
    · change _ ≫ₛ proj f = _ ≫ₛ proj f
      rw [Category.assoc,map_proj,← Category.assoc,he,pb.w]
    · change _ ≫ₛ forget f = _ ≫ₛ forget f
      rw [Category.assoc,map_forget]
      exact hf
  have : Flat (modelMap f σ rfl) :=
    MorphismProperty.of_isPullback (model_square f σ rfl).flip (Gr.fpqc_field σ).1.2
  obtain ⟨w,hw⟩ := cl_surj m x.val
  rw [← hw]
  refine Eq.trans ?_ (changeBase_cl (projectBase a) (proj f) d m w).symm
  change chowIso e.symm m (cl m (pullCycle (modelMap f σ rfl) w)) = _
  rw [chowIso_cl,Iso.symm_inv,pull_comp,comm]

include ha in
/-- 拡大側の有理点や CH² の生成を仮定せずに、二倍を基礎体へ戻す。 -/
theorem twice_descends (m : ℤ) (y : degree (model ((σ).comp f)) m 2) :
    ∃ x : degree (model f) m 2, baseRes f σ m x.val = (2 : ℤ) • y.val := by
  obtain ⟨z,hz⟩ := affine_test f a ha m y
  exact hz 2 (twice_test f a ha m z)

#print axioms twice_test
#print axioms affine_test
#print axioms twice_descends
end
end H4.Tower
end
