import H4Work05SpanBase
import H4SeedGrHyperplane

/-! # 列を忘れるときの射影閉包のデカルト正方形 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.LM H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

local infixr:80 " ≫ₘ " => CategoryTheory.CategoryStruct.comp
variable {i : I} {a : Level i.val} (z : StageOver a)

abbrev vector := t i z ≫ pullback.snd a.s.π Taut.bundle
abbrev coords := intoAffine (q i z) (vector z)
abbrev pointAt := coords z ≫ Box.point (field i z)
abbrev second := pullback.snd (field i z) (projectiveMap Symmetric.F 15)

theorem embed_fst : embed z ≫ₘ Box.base (field i z) = q i z := by
  rw [embed,Category.assoc,Box.affine_base]
  exact vector_base ..

theorem embed_snd : embed z ≫ₘ second z = pointAt z ≫ₘ Box.ι Symmetric.F := by
  rw [embed,Box.affine,Category.assoc,Category.assoc,second,Box.patch,pullback.lift_snd,
    Box.right,Box.tab,pullback.lift_snd_assoc,pointAt,Category.assoc]

theorem field_eq : field i z = z.down ≫ₘ field 0 firstStage := by
  change z.down ≫ₘ fieldMap = z.down ≫ₘ 𝟙 P ≫ₘ fieldMap
  rw [Category.id_comp]

theorem point_base : pointAt z ≫ₘ Box.ι Symmetric.F ≫ₘ projectiveMap Symmetric.F 15 =
    q i z ≫ₘ field i z := by
  rw [← Category.assoc,← embed_snd,Category.assoc,second,← pullback.condition,
    ← Category.assoc,← Box.base,embed_fst]

theorem point_coord (l : Fin 15) : Segre.coord (m:=15) (i:=0) (k:=Symmetric.F)
    (pointAt z) l.succ = Taut.read (vector z) l := by
  rw [pointAt,Segre.coord_comp,Box.point,Segre.coord_make,Box.vec,Fin.cons_succ]
  exact congrFun (vector_coord _ _) l

theorem vector_square :
    ∃ u : totalSpace i z ⟶ totalSpace 0 firstStage,
      IsPullback u (q i z) (q 0 firstStage) z.down ∧
      u ≫ₘ vector (i:=0) firstStage = vector z := by
  have e : (z.map ≫ a.s.π) = z.down ≫ₘ firstStage.map ≫ₘ start.s.π := by
    change (z.map ≫ a.s.π) = z.down ≫ₘ toGr ≫ₘ 𝟙 scheme
    rw [Category.comp_id,z.square.w]
  have outer : IsPullback (q i z) (vector z)
      (z.down ≫ firstStage.map ≫ start.s.π) Taut.bundle := by rw [← e]; exact squares z
  let h := squares (i:=0) firstStage
  let u := h.lift (q i z ≫ z.down) (vector z) (by rw [Category.assoc,outer.w])
  have hv : u ≫ₘ vector (i:=0) firstStage = vector z := h.lift_snd ..
  have hu : u ≫ₘ q 0 firstStage = q i z ≫ₘ z.down := h.lift_fst ..
  exact ⟨u,(IsPullback.of_right (by rw [hv]; exact outer.flip) hu h.flip),hv⟩

theorem point_eq (u : totalSpace i z ⟶ totalSpace 0 firstStage)
    (sq : IsPullback u (q i z) (q 0 firstStage) z.down)
    (hv : u ≫ₘ vector (i:=0) firstStage = vector z) :
    u ≫ₘ pointAt (i:=0) firstStage = pointAt z := by
  apply Segre.chart_ext (m:=15) (k:=Symmetric.F) (i:=0)
  · change (u ≫ pointAt (i:=0) firstStage) ≫ₘ Box.ι Symmetric.F ≫ₘ projectiveMap Symmetric.F 15 =
      pointAt z ≫ₘ Box.ι Symmetric.F ≫ₘ projectiveMap Symmetric.F 15
    rw [Category.assoc,point_base,point_base,← Category.assoc,sq.w,Category.assoc,← field_eq]
  · intro l
    cases l using Fin.cases with
    | zero => rw [Segre.coord_self,Segre.coord_self]
    | succ l =>
      rw [Segre.coord_comp,point_coord,point_coord,← hv,Taut.read_comp]
      rfl

theorem box_square :
    ∃ u : Box.B (field i z) ⟶ Box.B (field 0 firstStage),
      IsPullback u (Box.base (field i z)) (Box.base (field 0 firstStage)) z.down ∧
      u ≫ₘ second (i:=0) firstStage = second z := by
  let h := IsPullback.of_hasPullback (field 0 firstStage) (projectiveMap Symmetric.F 15)
  have outer : IsPullback (Box.base (field i z)) (second z)
      (z.down ≫ field 0 firstStage) (projectiveMap Symmetric.F 15) := by
    rw [← field_eq]; exact IsPullback.of_hasPullback _ _
  let u := h.lift (Box.base (field i z) ≫ z.down) (second z) (by rw [Category.assoc,outer.w])
  have hv : u ≫ₘ second (i:=0) firstStage = second z := h.lift_snd ..
  have hu : u ≫ₘ Box.base (field 0 firstStage) = Box.base (field i z) ≫ₘ z.down := h.lift_fst ..
  exact ⟨u,IsPullback.of_right (by rw [hv]; exact outer.flip) hu h.flip,hv⟩

/-- 同次座標を保つ射影閉包の基底変換。無限遠も含めた概形上の等式。 -/
theorem projective_square :
    ∃ r : closure z ⟶ closure (i:=0) firstStage,
      IsPullback r (projective z) (projective (i:=0) firstStage) z.down ∧
      r ≫ₘ homogeneous (i:=0) firstStage = homogeneous z := by
  obtain ⟨u,hu,hv⟩ := vector_square z
  obtain ⟨d,hd,hd₂⟩ := box_square z
  have : Flat d := MorphismProperty.of_isPullback hd.flip inferInstance
  have e : u ≫ₘ embed (i:=0) firstStage = embed z ≫ₘ d := by
    apply pullback.hom_ext
    · change (u ≫ embed (i:=0) firstStage) ≫ₘ Box.base _ = (embed z ≫ d) ≫ₘ Box.base _
      rw [Category.assoc,Category.assoc,hd.w,embed_fst,← Category.assoc,embed_fst,hu.w]
    · change (u ≫ embed (i:=0) firstStage) ≫ₘ second _ = (embed z ≫ d) ≫ₘ second _
      rw [Category.assoc,Category.assoc,hd₂,embed_snd,embed_snd,← Category.assoc,point_eq z u hu hv]
  have outer : IsPullback u (embed z ≫ Box.base (field i z))
      (embed (i:=0) firstStage ≫ Box.base (field 0 firstStage)) z.down := by
    rw [embed_fst,embed_fst]; exact hu
  obtain ⟨r,hr⟩ := image_square (outer.of_bot e hd)
  refine ⟨r,hr.paste_vert hd,?_⟩
  rw [homogeneous,homogeneous,← Category.assoc,hr.w,Category.assoc]
  exact congrArg ((embed z).imageι ≫ₘ ·) hd₂

#check @projective_square
#print axioms projective_square
end H4.Work.T05.OnFiber.Compactification
end
