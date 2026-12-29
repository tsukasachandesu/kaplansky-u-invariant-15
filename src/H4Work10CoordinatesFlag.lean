import H4Work10CoordinatesTransport

/-! # 旗の実際の CH² 制限と対角模型での制限の同定

各段の Data.map を代表で計算し、Along の合成と同じ射の合成を取る。
終点の同型と制限の一致は同時に得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15 Kap15.LowFlag
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.IncidenceChart
open H4.LM H4.LM.BaseChange H4Coordinates QuadricCycle.Chart
namespace H4.Work.T10.Family
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
attribute [local instance] noethStage

variable {F E : Type} [Field F] [Field E] {V W : Scheme.{0}}
    {v : V ⟶ Spec (.of F)} {w : W ⟶ Spec (.of E)}

theorem data_pull {n : ℕ} {b : Fin n → F} [IsIntegral (projective b)]
    (d : Data v b) [AlgebraicGeometry.IsNoetherian (fiber (projectBase b) v)]
    (y : Two V) (z : Z V) (hy : y.val = cl 8 z) :
    (d.map y).val = cl 8 (pullCycle (pullback.snd (eta (projective b) ≫ₛ projectBase b) v) z) := by
  have := d.integral
  have := d.ft
  have := d.qc
  have := d.quadric
  have := LowFlag.proper b
  have := Diagonal.noeth v
  have := Diagonal.noeth (pullback.fst v (projectBase b) ≫ₛ v)
  let a := Flag.conditions_of_geometricallyReduced (pullback.fst v (projectBase b))
  change Low.changeBase v (projectBase b) a 8 y.val = _
  rw [hy,changeBase_cl]

variable {σ : F →+* E} {ds : List ℕ}

theorem along_pull {r : Two V →+ Two W} (h : Along σ ds v w r)
    [hn : AlgebraicGeometry.IsNoetherian W] :
    ∃ j : W ⟶ V, IsPullback j w v (Spec.map (CommRingCat.ofHom σ)) ∧
      ∀ (y : Two V) (z : Z V), y.val = cl 8 z → (r y).val = cl 8 (pullCycle j z) := by
  revert hn
  induction h with
  | @nil K _ A u =>
    intro hn
    refine ⟨𝟙 A,?_,?_⟩
    · change IsPullback _ _ _ (Spec.map (𝟙 (CommRingCat.of K)))
      rw [Spec.map_id]
      exact IsPullback.id_horiz u
    · intro y z hy
      have hid : pullCycle (𝟙 A) z = z := Finsupp.ext fun t => pull_pre _ _ t
      rw [hid]
      exact hy
  | @cons K L _ _ n b hb _ A B u t _ d q es s tail ih =>
    intro hn
    obtain ⟨j,hj,eq⟩ := @ih hn
    have pb := nextBase_pullback b hb u
    have e := hj.paste_horiz pb
    rw [← Spec.map_comp] at e
    refine ⟨_,e,?_⟩
    have : LocallyOfFiniteType (nextBase b hb u) := MorphismProperty.of_isPullback pb d.ft
    have : QuasiCompact (nextBase b hb u) := MorphismProperty.of_isPullback pb d.qc
    have := Diagonal.noeth (nextBase b hb u)
    have : Flat j := MorphismProperty.of_isPullback hj.flip (Gr.fpqc_field q).1.2
    have : Flat (pullback.snd (eta (projective b) ≫ₛ projectBase b) u) :=
      MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field _).1.2
    intro y z hy
    rw [AddMonoidHom.comp_apply,eq _ _ (data_pull d y z hy),pull_comp]

variable {f : K₀ →+* F}

/-- ordinary_step の on_two に使える同型。標数零の拡大に対する整数制限を
    法 8 に落としたものが、旗に沿った全射そのものになる。 -/
theorem along_transport {r : Two (model f) →+ Two W} (h : Along σ ds (proj f) w r) :
    ∃ e : W ≅ model (σ.comp f), e.hom ≫ₛ proj (σ.comp f) = w ∧
      ∀ y, (r y).val = (chowIso e 8).symm (baseRes f σ 8 y.val) := by
  obtain ⟨_,pb⟩ := h.base_change
  have : LocallyOfFiniteType w := MorphismProperty.of_isPullback pb inferInstance
  have : QuasiCompact w := MorphismProperty.of_isPullback pb inferInstance
  have := Diagonal.noeth w
  obtain ⟨j,hj,eq⟩ := along_pull h
  obtain ⟨e,he,hf⟩ := model_iso (f:=f) (g:=σ) hj
  have comm : e.hom ≫ₛ modelMap f σ rfl = j := by
    apply pullback.hom_ext
    · change _ ≫ₛ proj f = _ ≫ₛ proj f
      rw [Category.assoc,map_proj,← Category.assoc,he,hj.w]
    · change _ ≫ₛ forget f = _ ≫ₛ forget f
      rw [Category.assoc,map_forget]
      exact hf
  have : Flat (modelMap f σ rfl) :=
    MorphismProperty.of_isPullback (model_square f σ rfl).flip (Gr.fpqc_field σ).1.2
  refine ⟨e,he,fun y => ?_⟩
  obtain ⟨z,hz⟩ := cl_surj 8 y.val
  rw [eq y z hz.symm,← hz]
  change _ = chowIso e.symm 8 (cl 8 (pullCycle (modelMap f σ rfl) z))
  rw [chowIso_cl,Iso.symm_inv,pull_comp,comm]

#print axioms data_pull
#print axioms along_pull
#print axioms along_transport
end H4.Work.T10.Family
end
