import H4Work10CoordinatesTransport

/-! # 初期比較の共通分裂模型と整数 Chow 制限

一般対称形式の体 F 上で選んだ分裂模型を比較先に固定する。
Gr.fiber と対角模型の同型は両辺で同じものを用いる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.BaseChange H4.LM.Truncated
namespace H4.Work.T10.Family
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
attribute [local instance] noethStage

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (σ : F →+* E)

theorem baseRes8 : baseRes f σ 8 = mod8 (baseRes f σ 0) :=
  onChow_mod8 _ (base_field f σ 8) (base_field f σ 0)

theorem splitRes8 : splitRes f σ 8 = mod8 (splitRes f σ 0) :=
  onChow_mod8 _ (across_field f σ 8) (across_field f σ 0)

/-- 二段の制限は合成体準同型での制限と一致する。 -/
theorem baseRes_comp {L : Type} [Field L] (τ : E →+* L) (m : ℤ) (z : CH (model f) m) :
    baseRes (σ.comp f) τ m (baseRes f σ m z) = baseRes f (τ.comp σ) m z := by
  have e : modelMap (σ.comp f) τ rfl ≫ₛ modelMap f σ rfl = modelMap f (τ.comp σ) rfl := by
    apply pullback.hom_ext
    · change _ ≫ₛ proj f = _ ≫ₛ proj f
      rw [Category.assoc,map_proj,← Category.assoc,map_proj,Category.assoc,← Spec.map_comp,map_proj]
      rfl
    · change _ ≫ₛ forget f = _ ≫ₛ forget f
      rw [Category.assoc,map_forget,map_forget,map_forget]
      rfl
  have : Flat (modelMap (σ.comp f) τ rfl) :=
    MorphismProperty.of_isPullback (model_square _ τ rfl).flip (Gr.fpqc_field τ).1.2
  have : Flat (modelMap f σ rfl) :=
    MorphismProperty.of_isPullback (model_square f σ rfl).flip (Gr.fpqc_field σ).1.2
  obtain ⟨w,rfl⟩ := cl_surj m z
  apply congrArg (cl m)
  change pullCycle (modelMap (σ.comp f) τ rfl) (pullCycle (modelMap f σ rfl) w) =
    pullCycle (modelMap f (τ.comp σ) rfl) w
  rw [pull_comp,e]
  rfl

variable (terms : ∀ {L : Type} [Field L] (g : K₀ →+* L), Terms (proj g))
    (B : ∀ {L : Type} [Field L] (g : K₀ →+* L), IntegralBasis (splitModel g))

open H4.Generic.Cycles.Frame in
theorem coordinates_field
    {Q : Op (splitModel f)} {U : Op (splitModel (σ.comp f))}
    {a : CH (splitModel f) 0} {c : CH (splitModel (σ.comp f)) 0}
    (hb : normalized (B f) Q a) (hd : normalized (B (σ.comp f)) U c)
    (unit : splitRes f σ 0 a = c)
    (comm : ∀ i z, splitRes f σ 0 (Q i z) = U i (splitRes f σ 0 z))
    (x : M₂ @terms f) (y : M₂ @terms (σ.comp f))
    (hy : y.val = restrictAll (baseRes f σ 8) x.val) :
    coordinates (σ.comp f) @terms @B y = coordinates f @terms @B x := by
  rw [baseRes8] at hy
  exact coordinates_map f @terms @B σ hb hd (baseRes f σ 0) (splitRes f σ 0)
    unit comm (field_square f σ 0) x y hy

namespace Initial
local notation "ι₀" => RingHom.id K₀
abbrev toGeneric := Symmetric.embed.comp ι₀
abbrev target := splitModel toGeneric
def diagonal : Gr.fiber ≅ model toGeneric := Gr.diagonal_iso.choose

def h (m : ℤ) : CH (model ι₀) m →+ CH Gr.fiber m :=
  (chowIso diagonal m).symm.toAddMonoidHom.comp (baseRes ι₀ Symmetric.embed m)

def s (m : ℤ) : CH Gr.fiber m →+ CH target m :=
  (restriction toGeneric m).comp (chowIso diagonal m).toAddMonoidHom

def lift : CH (splitModel ι₀) 0 →+ CH target 0 := splitRes ι₀ Symmetric.embed 0

theorem square (m : ℤ) (y : CH (model ι₀) m) :
    s m (h m y) = splitRes ι₀ Symmetric.embed m (restriction ι₀ m y) := by
  change restriction toGeneric m
    (chowIso diagonal m ((chowIso diagonal m).symm (baseRes ι₀ Symmetric.embed m y))) = _
  rw [AddEquiv.apply_symm_apply,field_square]

/-- Direct.initial に渡す法 8 の正方形。右辺の lift は整数係数。 -/
theorem sq (y : CH (model ι₀) 8) :
    s 8 (h 8 y) = mod8 lift (restriction ι₀ 8 y) := by
  rw [square,splitRes8]
  rfl

local instance : AlgebraicGeometry.IsNoetherian Gr.fiber :=
  Diagonal.noeth (IAS.genericMap Gr.π)

private theorem diagonal_over : diagonal.inv ≫ₛ Gr.scalar = proj toGeneric := by
  have he : diagonal.hom ≫ₛ proj toGeneric = Gr.scalar := Gr.diagonal_iso.choose_spec.1
  rw [← he,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

theorem h_pullback :
    IsPullback (diagonal.hom ≫ₛ modelMap ι₀ Symmetric.embed rfl) Gr.scalar (proj ι₀) Gr.embed := by
  exact (model_square ι₀ Symmetric.embed rfl).of_iso diagonal.symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp) (by simp [diagonal_over]) (by simp) (by simp [Gr.embed])

theorem s_pullback :
    IsPullback (splitMap toGeneric ≫ₛ diagonal.inv) (proj ((inclusion toGeneric).comp toGeneric))
      Gr.scalar (Spec.map (CommRingCat.ofHom (inclusion toGeneric))) := by
  exact (split_square toGeneric).of_iso (Iso.refl _) diagonal.symm (Iso.refl _)
    (Iso.refl _) (by simp) (by simp) (by simp [diagonal_over]) (by simp)

/-- 初期の二射が実際の模型の射の引き戻しであることを代表上で計算。 -/
theorem h_cl (m : ℤ) (z : Z (model ι₀)) :
    h m (cl m z) = cl m (pullCycle (diagonal.hom ≫ₛ modelMap ι₀ Symmetric.embed rfl) z) := by
  have : Flat (modelMap ι₀ Symmetric.embed rfl) :=
    MorphismProperty.of_isPullback (model_square ι₀ Symmetric.embed rfl).flip (Gr.fpqc_field Symmetric.embed).1.2
  change chowIso diagonal.symm m (cl m (pullCycle (modelMap ι₀ Symmetric.embed rfl) z)) = _
  rw [chowIso_cl,Iso.symm_inv,pull_comp]

theorem s_cl (m : ℤ) (z : Z Gr.fiber) :
    s m (cl m z) = cl m (pullCycle (splitMap toGeneric ≫ₛ diagonal.inv) z) := by
  have : Flat (splitMap toGeneric) :=
    MorphismProperty.of_isPullback (split_square toGeneric).flip
      (Gr.fpqc_field (inclusion toGeneric)).1.2
  change restriction toGeneric m (chowIso diagonal m (cl m z)) = _
  rw [chowIso_cl]
  exact congrArg (cl m) (pull_comp (splitMap toGeneric) diagonal.inv z)

#print axioms baseRes_comp
#print axioms h_pullback
#print axioms s_pullback
#print axioms square
#print axioms sq
#print axioms h_cl
#print axioms s_cl
#print axioms coordinates_field
end Initial
end H4.Work.T10.Family
end
