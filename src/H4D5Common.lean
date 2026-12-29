import H4D5Smooth
import H4D3Moments

/-! # D5　補正群の同型と共通模型での保存
比較射による制限を同型の両方向に適用する。各体上の射影化の選択をそろえる必要はない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kaplansky Kap15 Kap15.LowFlag
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Product Kap15.H4Coordinates
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.LM.BaseChange
open H4.Work.T06 H4.Work.T10 H4.Work.T10.Family H4.Stacks433.A3
namespace H4.Stacks433.D5
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 300000

section
variable {F : Type} [Field F] [CharZero F] {X Y : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    {p : X ⟶ Spec (.of F)} {q : Y ⟶ Spec (.of F)} [Smooth p] [Smooth q]
    [QuasiCompact p] [QuasiCompact q]
    (e : Y ≅ X) (he : e.hom ≫ₛ p = q) (M : Models p) (N : Models q)
include he in
theorem iso_maps :
    (corrected (chernData M).terms).M 2 ≤
      ((corrected (chernData N).terms).M 2).comap (restrictAll (chowIso e 8).symm.toAddMonoidHom) := by
  have pb : IsPullback e.hom q p (Spec.map (CommRingCat.ofHom (RingHom.id F))) := by
    change IsPullback e.hom q p (Spec.map (𝟙 (CommRingCat.of F)))
    rw [Spec.map_id]
    exact .of_horiz_isIso ⟨by rw [he,Category.comp_id]⟩
  have hd := principal_of_field pb 8
  have ch : (chowIso e 8).symm.toAddMonoidHom = onChow e.hom 8 hd := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := cl_surj 8 x
    exact chowIso_cl e.symm 8 z
  rw [ch]
  apply maps_two
  intro A _
  exact smooth_source_mem pb A (.of_hasPullback A.f e.hom)
    M projections N projections (Work.T03.projection_norm _) (Work.T03.projection_norm _) hd

/-- 補正次数 2 の同型。値は Chow 群上の同型を三成分に作用させたもの。 -/
def iso_two (h : e.hom ≫ₛ p = q) : (corrected (chernData M).terms).M 2 ≃ (corrected (chernData N).terms).M 2 where
  toFun x := ⟨restrictAll (chowIso e 8).symm.toAddMonoidHom x.val,iso_maps e h M N x.property⟩
  invFun y := ⟨restrictAll (chowIso e 8).toAddMonoidHom y.val,iso_maps e.symm (by rw [← h]; simp) N M y.property⟩
  left_inv x := by
    apply Subtype.ext
    let c := chowIso e 8
    change (c (c.symm x.val.1),c (c.symm x.val.2.1),c (c.symm x.val.2.2)) = x.val
    rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  right_inv x := by
    apply Subtype.ext
    let c := chowIso e 8
    change (c.symm (c x.val.1),c.symm (c x.val.2.1),c.symm (c x.val.2.2)) = x.val
    rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]

end

attribute [local instance] H4.Work.T10.Family.noethStage H4.Work.T10.Family.stageIntegral
abbrev ModelFamily := ∀ {L : Type} [Field L] (k : K₀ →+* L), Models (proj k)

def terms (M : ModelFamily) {L : Type} [Field L] (k : K₀ →+* L) : Terms (proj k) :=
  letI := charZero_stage k
  (chernData (M k)).terms

section
local notation "ι₀" => RingHom.id K₀
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth (IAS.genericMap Gr.π)

/-- 共通模型の初期段で使う制限。 -/
theorem initial_src (M : ModelFamily) (N : Models (IAS.genericMap Gr.π)) :
    ∀ a : Source (proj ι₀), Corrected.codim a = 2 ∨ Corrected.codim a = 5 ∨ Corrected.codim a = 8 →
    restrictAll (Family.Initial.h 8) ((corrected (terms @M ι₀)).gen a) ∈
      (corrected (chernData N).terms).M (Corrected.codim a) := by
  have he : Family.Initial.diagonal.hom ≫ₛ proj Family.Initial.toGeneric = IAS.genericMap Gr.π :=
    Gr.diagonal_iso.choose_spec.1
  exact src_of_models (f:=ι₀) (g:=Symmetric.embed) (q:=IAS.genericMap Gr.π)
    Family.Initial.diagonal he (M ι₀) N
end

open H4.Initial H4.Work.T09.Direct H4.CommonField
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F} {g : F →+* E}
    {τ : Symmetric.F →+* ℂ} {ρ : E →+* ℂ}
    {Y : Scheme.{0}} [IsIntegral Y] {q : Y ⟶ Spec (.of E)}
    [AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType q] [QuasiCompact q]
    (M : ModelFamily) (b : Tests (Target τ))

/-- 保存の一段。D5 の所属と模型の同定は内部で構成する。 -/
theorem along_model [CharZero E] (N : Models q) {ds : List ℕ} {r : Two (model f) →+ Two Y}
    (path : Along g ds (proj f) q r)
    (h : ρ.comp (g.comp f) = H4.CommonField.root τ)
    (valid : ∀ x : Family.M₂ (@terms @M) f, Valid (raw (@terms @M) b (f:=f) (σ:=ρ.comp g) h x))
    {s : Resolution q} (ker : (corrected (chernData N).terms).Formula s 2)
    (par : let e := (along_transport (f:=f) (σ:=g) path).choose
           ∀ a : Source q, Corrected.codim a = 5 →
      (H4.Work.T09.Direct.read b 8 (via (f:=f) (g:=g) (ρ:=ρ) e h ((corrected (chernData N).terms).gen a).2.1)).val % 2 =
      (H4.Work.T09.Direct.read b 2 (via (f:=f) (g:=g) (ρ:=ρ) e h ((corrected (chernData N).terms).gen a).1)).val % 2) :
    ∃ d : Kap15.LowFlag.Reduction (corrected (chernData N).terms)
      (coords (@terms @M) b (f:=f) (σ:=ρ.comp g) h)
      (twoMap (reduction (terms @M f)) ∘ identify (terms @M f))
      (coords (@terms @M) b (f:=g.comp f) (σ:=ρ) h) r,
      ∀ x, d.read (d.identify x).val = raw (@terms @M) b (f:=g.comp f) (σ:=ρ) h x := by
  let e := (along_transport (f:=f) (σ:=g) path).choose
  have he : e.hom ≫ₛ proj (g.comp f) = q := (along_transport (f:=f) (σ:=g) path).choose_spec.1
  have eq : ∀ y, (r y).val = CommonField.change (f:=f) (g:=g) e y.val := (along_transport (f:=f) (σ:=g) path).choose_spec.2
  have := charZero_stage f
  have : Smooth q := by rw [← he]; infer_instance
  let l := (identify (terms @M (g.comp f))).trans (iso_two e (M (g.comp f)) N he)
  exact onModel (f:=f) (g:=g) (ρ:=ρ) (t:=(chernData N).terms) (@terms @M) b e h l (fun _ => rfl)
    (alongStep (f:=f) (g:=g) (ρ:=ρ) (t:=(chernData N).terms) (@terms @M) b path e eq h valid
      (src_of_models (f:=f) (g:=g) e he (M f) N) ker par)
    (fun _ => rfl)

#print axioms iso_two
#print axioms initial_src
#print axioms along_model
end H4.Stacks433.D5
end
