import H4Eq9DirDetect

/-! # 式 (9)　模型の Grassmann チャート上の標準枠

担当：Claude（`H4Eq9Split.md`）。監査書 §3.2 の入力。

`E` は模型 `V` 上の局所的な標準枠。微分するのはこの `E` だけで、補助空間にしかない
係数行列は微分しない。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.Cycles H4.Generic.IncidenceChart H4.LM H4.Work.T17
open H4.Work.T10.Family H4.Work.T05.Plucker Kap15
open Hironaka
namespace H4.Stacks433.Eq9Dir
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] (f : K₀ →+* F)

/-- 模型の開集合と、その上の Grassmann チャート。 -/
structure GrChart where
  dom : (model f).Opens
  e : Gr.Index
  y : (dom : Scheme) ⟶ Gr.chart
  h : CategoryStruct.comp dom.ι (toGrass f) = CategoryStruct.comp y (Gr.ι e)

/-- 全ての点はいずれかのチャートに入る。 -/
theorem exists_chart (x : model f) : ∃ c : GrChart f, x ∈ c.dom := by
  obtain ⟨e, z, hz⟩ := Gr.data.ι_jointly_surjective (toGrass f x)
  let dom : (model f).Opens := toGrass f ⁻¹ᵁ (Gr.ι e).opensRange
  have range : Set.range (CategoryStruct.comp dom.ι (toGrass f)) ⊆ Set.range (Gr.ι e) := by
    rintro _ ⟨t, rfl⟩
    exact t.2
  refine ⟨⟨dom, e, IsOpenImmersion.lift (Gr.ι e) (CategoryStruct.comp dom.ι (toGrass f)) range,
    (IsOpenImmersion.lift_fac _ _ _).symm⟩, ?_⟩
  exact ⟨z, hz⟩

namespace GrChart
variable {f} (c : GrChart f)

/-- チャート上の全体切断を模型の茎で読む。 -/
def germ (x : model f) (hx : x ∈ c.dom) : Γ((c.dom : Scheme), ⊤) →+* LocalRing x :=
  ((model f).presheaf.germ c.dom x hx).hom.comp c.dom.topIso.hom.hom

/-- 茎の上の標準枠。 -/
def frame (x : model f) (hx : x ∈ c.dom) : Matrix V Generic.IncidenceChart.U (LocalRing x) :=
  (Gr.frame c.e c.y).map (c.germ x hx)

theorem pivot (x : model f) (hx : x ∈ c.dom) : Gr.rows c.e (c.frame x hx) = 1 := by
  have h := congrArg (fun M => M.map (c.germ x hx)) (Gr.rows_self c.e c.y)
  change (Gr.rows c.e (Gr.frame c.e c.y)).map (c.germ x hx) =
    (1 : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U Γ((c.dom : Scheme), ⊤)).map
      (c.germ x hx) at h
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact h

/-- 非ピボット行がアフィン座標そのもの。 -/
theorem coord_entry (x : model f) (hx : x ∈ c.dom) (w : W) (j : Generic.IncidenceChart.U) :
    c.frame x hx (c.e (.inr w)) j = c.germ x hx (c.y.appTop (Gr.coords w j)) := by
  change c.germ x hx (Gr.frame c.e c.y (c.e (.inr w)) j) = _
  rw [Gr.frame_eq]
  change c.germ x hx (graph (Gr.coords.map c.y.appTop.hom) (c.e.symm (c.e (.inr w))) j) = _
  rw [c.e.symm_apply_apply]
  rfl

end GrChart

/-- 模型上の対角形式。成分は基礎体の定数。 -/
def form (x : model f) : Matrix V V (LocalRing x) :=
  diagonal fun a => stalkAlgebraMap F (proj f) x (coeff f a)

namespace GrChart
variable {f} (c : GrChart f)

theorem germ_const (x : model f) (hx : x ∈ c.dom) (a : F) :
    c.germ x hx (H4.LM.Segre.read (CategoryStruct.comp c.dom.ι (proj f)) a) =
      stalkAlgebraMap F (proj f) x a := by
  change (model f).presheaf.germ c.dom x hx
    (c.dom.topIso.hom (H4.LM.Segre.read (CategoryStruct.comp c.dom.ι (proj f)) a)) = _
  rw [H4.LM.Segre.read_comp]
  change (model f).presheaf.germ c.dom x hx (c.dom.topIso.hom
    (c.dom.ι.appTop (H4.LM.Segre.read (proj f) a))) = (model f).presheaf.germ ⊤ x trivial
      (sectionsAlgebraMap F (proj f) ⊤ a)
  have e : H4.LM.Segre.read (proj f) a = sectionsAlgebraMap F (proj f) ⊤ a := by
    simp [H4.LM.Segre.read, sectionsAlgebraMap, Scheme.Hom.appLE]
  rw [e, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  change (model f).presheaf.germ c.dom x hx ((model f).presheaf.map _
    ((model f).presheaf.map _ (sectionsAlgebraMap F (proj f) ⊤ a))) = _
  exact ((model f).presheaf.germ_res_apply _ x hx _).trans
    ((model f).presheaf.germ_res_apply _ x _ _)

/-- 枠は全等方。任意の試験射で成り立つ直交条件をチャートに適用する。 -/
theorem isotropic (x : model f) (hx : x ∈ c.dom) :
    (c.frame x hx)ᵀ * form f x * c.frame x hx = 0 := by
  have o : Gr.orthogonal (H4.Work.T05.Plucker.diagAt (coeff f)
      (CategoryStruct.comp c.dom.ι (proj f))) (CategoryStruct.comp c.dom.ι (toGrass f)) := by
    rw [diag_model, Category.assoc, ← projection_over]
    rw [toGrass, ← Category.assoc, ← Category.assoc]
    exact @H4.Work.T17.universal _ (CategoryStruct.comp c.dom.ι (groundProjection f))
  have h := o (𝟙 _) c.e c.y (by rw [Category.id_comp]; exact c.h)
  rw [Scheme.Hom.id_appTop] at h
  have m := congrArg (fun M : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U
    Γ((c.dom : Scheme), ⊤) => M.map (c.germ x hx)) h
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map, Matrix.map_zero _ (map_zero _)] at m
  have d : ((H4.Work.T05.Plucker.diagAt (coeff f) (CategoryStruct.comp c.dom.ι (proj f))).map
      (𝟙 Γ((c.dom : Scheme), ⊤) : _ ⟶ _).hom).map (c.germ x hx) = form f x := by
    ext a b
    by_cases e : a = b
    · subst e
      simp only [Matrix.map_apply, H4.Work.T05.Plucker.diagAt, form, diagonal_apply_eq,
        Function.comp_apply, CommRingCat.hom_id, RingHom.id_apply]
      exact c.germ_const x hx _
    · simp [H4.Work.T05.Plucker.diagAt, form, e]
  rw [d] at m
  exact m

theorem germ_res (x : model f) (W' : (model f).Opens) (le : W' ≤ c.dom)
    (hx : x ∈ W') (s : Γ((c.dom : Scheme), ⊤)) :
    (model f).presheaf.germ W' x hx
      (W'.topIso.hom (((model f).homOfLE le).appTop s)) = c.germ x (le hx) s := by
  change _ = (model f).presheaf.germ c.dom x (le hx) (c.dom.topIso.hom s)
  have e : W'.topIso.hom (((model f).homOfLE le).appTop s) =
      (model f).presheaf.map (homOfLE le).op (c.dom.topIso.hom s) := by
    rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    rfl
  rw [e]
  exact (model f).presheaf.germ_res_apply (homOfLE le) x hx _

/-- 重なりでは二つの枠は茎上の可逆行列で移り合う。 -/
theorem change (c' : GrChart f) (x : model f) (hx : x ∈ c.dom) (hx' : x ∈ c'.dom) :
    ∃ G : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U (LocalRing x),
      IsUnit G.det ∧ c'.frame x hx' = c.frame x hx * G := by
  let W' : (model f).Opens := c.dom ⊓ c'.dom
  have h₁ : W' ≤ c.dom := inf_le_left
  have h₂ : W' ≤ c'.dom := inf_le_right
  have hw : x ∈ W' := ⟨hx, hx'⟩
  let a := CategoryStruct.comp ((model f).homOfLE h₁) c.y
  let b := CategoryStruct.comp ((model f).homOfLE h₂) c'.y
  have same : CategoryStruct.comp a (Gr.ι c.e) = CategoryStruct.comp b (Gr.ι c'.e) := by
    simp only [a, b, Category.assoc, ← c.h, ← c'.h, Scheme.homOfLE_ι_assoc]
  obtain ⟨r, hr, q⟩ := Gr.same_of_eq same
  let g : Γ((W' : Scheme), ⊤) →+* LocalRing x :=
    ((model f).presheaf.germ W' x hw).hom.comp W'.topIso.hom.hom
  have ga (s) : g (((model f).homOfLE h₁).appTop s) = c.germ x hx s :=
    c.germ_res x W' h₁ hw s
  have gb (s) : g (((model f).homOfLE h₂).appTop s) = c'.germ x hx' s :=
    c'.germ_res x W' h₂ hw s
  refine ⟨r.map g, ?_, ?_⟩
  · rw [show (r.map g).det = g r.det from (RingHom.map_det g r).symm]
    exact hr.map g
  have k := congrArg (fun M => M.map g) q
  rw [show b = CategoryStruct.comp ((model f).homOfLE h₂) c'.y from rfl,
    show a = CategoryStruct.comp ((model f).homOfLE h₁) c.y from rfl,
    Gr.frame_comp, Gr.frame_comp, Matrix.map_mul] at k
  have l : ((Gr.frame c'.e c'.y).map ((model f).homOfLE h₂).appTop.hom).map g =
      c'.frame x hx' := by
    ext i j; exact gb _
  have m : ((Gr.frame c.e c.y).map ((model f).homOfLE h₁).appTop.hom).map g =
      c.frame x hx := by
    ext i j; exact ga _
  rw [l, m] at k
  exact k

end GrChart

#print axioms exists_chart
#print axioms GrChart.pivot
#print axioms GrChart.coord_entry
#print axioms GrChart.germ_const
#print axioms GrChart.isotropic
#print axioms GrChart.change
end H4.Stacks433.Eq9Dir
end
