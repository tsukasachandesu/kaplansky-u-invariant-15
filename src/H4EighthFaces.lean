import H4EighthOpen

/-! # 各段の座標旗を同じ射影閉包内で実現する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag
open H4.LM (projectiveSpace projectiveMap)
open H4.LM.Corrected H4.LM.IAS H4.Work.FlagProbe
namespace H4.Work.T05.OnFiber.Compactification.Faces
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {i : I} {a : Level i.val} (z : StageOver a)
open H4.Stacks433.Homogeneous H4.Work.T04.Hyperplane

theorem closed_face {d : ℕ} (hd : d < i.val) :
    Plane.FaceChart (field i z) d (O1 z) (fun x => point z x (d+1)) (fun x => point z x d) := by
  let p := Plane.baseMap (field i z) d
  let f := Plane.coordMap (field i z) d
  let sq : IsPullback f p (projectiveMap Fld (d+1)) (field i z) := planeSq z d
  let u := patchMap z sq
  have := patch_open z sq
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p
  have : Nonempty (A z (d+1)) := ⟨tip z (genericPoint z.Y) (d+1)⟩
  have : IsDominant u := ⟨u.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  have : IsSchemeTheoreticallyDominant u := IsSchemeTheoreticallyDominant.of_isDominant _
  have fresh : FreshThrough a.s i.val := a.good.fresh
  obtain ⟨g,hg,lin,tr⟩ := linear_map a.s (p ≫ₘ z.map) fresh (Nat.succ_le_of_lt hd) f
  let v := embedFace z (d+1)
  let m := pullback.lift p g (hg.trans sq.w).symm
  have mp : m ≫ₘ Box.base (field i z) = p := pullback.lift_fst ..
  have mg : m ≫ₘ second z = g := pullback.lift_snd ..
  have onOpen : u ≫ₘ m = v ≫ₘ embed z := by
    apply pullback.hom_ext
    · change (u ≫ₘ m) ≫ₘ Box.base _ = (v ≫ₘ embed z) ≫ₘ Box.base _
      rw [Category.assoc,mp,Category.assoc v,embed_fst]
      exact (patch_base z sq).trans (embedFace_base z _).symm
    · change (u ≫ₘ m) ≫ₘ second z = (v ≫ₘ embed z) ≫ₘ second z
      rw [Category.assoc,mg,Category.assoc v,embed_snd]
      exact patch_agrees z sq hg lin
  have le : (embed z).imageι.ker ≤ m.ker := by
    have eq : (u ≫ₘ m).ker = m.ker := by
      rw [Scheme.Hom.ker_comp,u.ker_eq_bot,Scheme.IdealSheafData.map_bot]
    rw [← eq,onOpen,show (embed z).imageι.ker = (embed z).ker from
      Scheme.IdealSheafData.ker_subschemeι _]
    exact Scheme.Hom.le_ker_comp _ _
  let e := IsClosedImmersion.lift (embed z).imageι m le
  have em : e ≫ₘ (embed z).imageι = m := IsClosedImmersion.lift_fac ..
  have ep : e ≫ₘ projective z = p := by rw [projective,← Category.assoc,em,mp]
  have eg : e ≫ₘ homogeneous z = g := by rw [homogeneous,← Category.assoc,em]; exact mg
  have eu : u ≫ₘ e = v ≫ₘ affine z := by
    apply (cancel_mono (embed z).imageι).mp
    rw [Category.assoc,em,onOpen,Category.assoc v,affine,Scheme.Hom.toImage_imageι]
  refine ⟨e,?_,?_,fun x => ?_⟩
  · have : Mono e := by
      constructor
      intro T r s h
      have base : r ≫ₘ p = s ≫ₘ p := by rw [← ep,← Category.assoc,h,Category.assoc]
      refine sq.hom_ext ?_ base
      exact linear_cancel a.s (p ≫ₘ z.map) fresh (Nat.succ_le_of_lt hd) hg lin
        (by rw [← Category.assoc,base,Category.assoc]) (by rw [← eg,← Category.assoc,h,Category.assoc])
    have := H4.LM.properProjectiveMap Fld (d+1)
    have : IsProper (e ≫ₘ projective z) := by rw [ep]; unfold p Plane.baseMap; infer_instance
    exact (IsClosedImmersion.iff_isProper_and_mono e).mpr ⟨IsProper.of_comp e (projective z),‹Mono e›⟩
  · rw [O1,bundle_pull,eg]
    exact tr
  · constructor
    · rw [← patch_tip z sq,← Scheme.Hom.comp_apply,eu,Scheme.Hom.comp_apply]
      exact at_tip z x _
    · rw [wall_tip,← Scheme.Hom.comp_apply,eu,Scheme.Hom.comp_apply]
      change affine z (embedFace z (d+1) (attach z d (tip z x d))) = _
      have h : attach z d ≫ₘ embedFace z (d+1) = embedFace z d := by
        rw [embedFace,← Category.assoc,attach_insert]
        rfl
      rw [← Scheme.Hom.comp_apply (attach z d),h]
      exact at_tip z x _

#print axioms closed_face
end H4.Work.T05.OnFiber.Compactification.Faces

namespace H4.Work.T05.OnFiber.Projective

theorem face_charts : FaceCharts :=
  fun i hi _d hd => Compactification.Faces.closed_face (i:=i) (stage i.val hi.le) hd

theorem face_cuts : FaceSteps := face_steps face_charts

#print axioms face_charts
#print axioms face_cuts
end H4.Work.T05.OnFiber.Projective
end
