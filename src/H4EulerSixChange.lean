import H4EulerGrassmannian
import H4EighthRestrict

/-!
# 普遍部分束の射影閉包を一般ファイバーへ制限する

係数体が変わっても、同じ十六の斉次座標で射影空間の基底変換と O(1) を比較する。
アフィン部分とその概形論的像の両方がデカルト正方形を作る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
open H4.LM H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.Two.Universal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Work.T04.Hyperplane Homogeneous
open Six.Local
namespace Change

variable {K L : Type} [Field K] [Field L] (D : Plane K) (A : Plane L) (d : A.Y ⟶ D.Y)

private theorem proj (B : Plane K) :
    B.second ≫ₘ projectiveMap K 15 = Box.base B.field ≫ₘ B.field := pullback.condition.symm

/-- 標準座標を使って二つの体の相対射影空間を直接比較する。 -/
theorem boxes :
    ∃ r : Box.B A.field ⟶ Box.B D.field,
      IsPullback r (Box.base A.field) (Box.base D.field) d ∧
        Same (std A.second) (std (r ≫ₘ D.second)) := by
  let g := Box.base A.field ≫ₘ d
  obtain ⟨j,⟨hj,h⟩,_⟩ := classify (g ≫ₘ D.field) (std_regular A.second) (std_spans A.second)
  let r := pullback.lift g j hj.symm
  have hr : r ≫ₘ Box.base D.field = g := pullback.lift_fst ..
  have jr : r ≫ₘ D.second = j := pullback.lift_snd ..
  refine ⟨r,IsPullback.mk' hr ?_ ?_,by rw [jr]; exact h⟩
  · intro T u v eu ev
    apply pullback.hom_ext ev
    change (u ≫ₘ A.second) = (v ≫ₘ A.second)
    apply hom_ext
    · rw [Category.assoc,Category.assoc,proj,← Category.assoc,ev,Category.assoc]
    have a := h.base u
    have b := h.base v
    rw [std_read,std_read,← jr,← Category.assoc,eu,Category.assoc,jr] at a
    rw [std_read,std_read] at b
    exact a.trans b.symm
  intro T a b hab
  obtain ⟨w,⟨hw,cw⟩,_⟩ := classify (b ≫ₘ A.field) (std_regular (a ≫ₘ D.second))
    (std_spans (a ≫ₘ D.second))
  let m := pullback.lift b w hw.symm
  have mb : m ≫ₘ Box.base A.field = b := pullback.lift_fst ..
  have mw : m ≫ₘ A.second = w := pullback.lift_snd ..
  have ma : m ≫ₘ g = a ≫ₘ Box.base D.field := by rw [hab,← mb,Category.assoc]
  refine ⟨m,?_,mb⟩
  apply pullback.hom_ext
  · change (m ≫ₘ r) ≫ₘ Box.base D.field = _
    rw [Category.assoc,hr,ma]
  change (m ≫ₘ r) ≫ₘ D.second = a ≫ₘ D.second
  rw [Category.assoc,jr]
  apply hom_ext
  · rw [Category.assoc,Category.assoc,hj,proj,← Category.assoc,ma,Category.assoc]
  have cm := h.base m
  rw [std_read,std_read,mw] at cm
  exact (cw.trans cm).symm

theorem vectors (e : d ≫ₘ D.ground = A.ground) :
    ∃ v : A.X ⟶ D.X, IsPullback v A.π D.π d ∧ v ≫ₘ D.vector = A.vector := by
  let v := D.square.lift (A.π ≫ₘ d) A.vector (by rw [Category.assoc,e,A.square.w])
  have hv : v ≫ₘ D.vector = A.vector := D.square.lift_snd ..
  exact ⟨v,IsPullback.of_right (by rw [hv,e]; exact A.square.flip) (D.square.lift_fst ..)
    D.square.flip,hv⟩

#print axioms boxes
#print axioms vectors

attribute [local instance] MvPolynomial.gradedAlgebra Plane.noeth

private theorem affine_coords (v : A.X ⟶ D.X) (hv : v ≫ₘ D.vector = A.vector) :
    Same (std (v ≫ₘ D.pointAt ≫ₘ Box.ι K)) (std (A.pointAt ≫ₘ Box.ι L)) := by
  rw [← Category.assoc]
  refine (chart_row (k:=K) (n:=15) (j:=0) (v ≫ₘ D.pointAt)).trans ?_
  have eq : Segre.coord (m:=15) (k:=K) (i:=0) (v ≫ₘ D.pointAt) =
      Segre.coord (m:=15) (k:=L) (i:=0) A.pointAt := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Segre.coord_self,Segre.coord_self]
    | succ i => exact (D.point_read v i).trans (by rw [hv]; exact (A.point_coord i).symm)
  rw [eq]
  exact (chart_row (k:=L) (n:=15) (j:=0) A.pointAt).symm

private theorem embeds {r : Box.B A.field ⟶ Box.B D.field}
    (hr : IsPullback r (Box.base A.field) (Box.base D.field) d)
    (sr : Same (std A.second) (std (r ≫ₘ D.second)))
    {v : A.X ⟶ D.X} (h : IsPullback v A.π D.π d) (hv : v ≫ₘ D.vector = A.vector) :
    (v ≫ₘ D.embed) = A.embed ≫ₘ r := by
  have base : (v ≫ₘ D.embed) ≫ₘ Box.base D.field = (A.embed ≫ₘ r) ≫ₘ Box.base D.field := by
    rw [Category.assoc v D.embed,Category.assoc A.embed r,D.embed_fst,hr.w,
      ← Category.assoc A.embed (Box.base A.field),A.embed_fst,h.w]
  apply pullback.hom_ext base
  change (v ≫ₘ D.embed) ≫ₘ D.second = (A.embed ≫ₘ r) ≫ₘ D.second
  apply hom_ext
  · rw [Category.assoc (v ≫ₘ D.embed),Category.assoc (A.embed ≫ₘ r),proj,← Category.assoc,
      base,Category.assoc (A.embed ≫ₘ r)]
  have t := sr.base A.embed
  rw [std_read,std_read,A.embed_snd] at t
  rw [Category.assoc v D.embed,Category.assoc A.embed r,D.embed_snd]
  exact (affine_coords D A v hv).trans t

/-- 係数体も変わり得る平坦な基底変換。超平面束の枠も同時に比較する。 -/
theorem square [Flat d] (e : d ≫ₘ D.ground = A.ground) :
    ∃ u : A.closure ⟶ D.closure, IsPullback u A.projective D.projective d ∧
      Nonempty (Cycles.Frames.FrameChange (D.O1.pull u) A.O1) := by
  obtain ⟨v,hv,ev⟩ := vectors D A d e
  obtain ⟨r,hr,sr⟩ := boxes D A d
  have : Flat r := MorphismProperty.of_isPullback hr.flip inferInstance
  have w := embeds D A d hr sr hv ev
  have outer : IsPullback v (A.embed ≫ₘ Box.base A.field)
      (D.embed ≫ₘ Box.base D.field) d := by
    rw [A.embed_fst,D.embed_fst]
    exact hv
  obtain ⟨u,hu⟩ := Compactification.image_square (outer.of_bot w hr)
  refine ⟨u,hu.paste_vert hr,?_⟩
  have t := sr.base A.embed.imageι
  rw [std_read,std_read,← Category.assoc,← hu.w,Category.assoc] at t
  rw [Plane.O1,Compactification.bundle_pull]
  exact change_of_sections (sectionAt _) (sectionAt _) (std_spans _) t.symm

#print axioms square

end Change

open H4.CommonField.Eighth (forget)

abbrev fiberPlane : Plane Symmetric.F :=
  Six.Local.atStage (i:=0) (a:=H4.Work.T05.start) firstStage (by decide)

/-- 通常の Gr の射影閉包と超平面束を一般ファイバーに移した正方形。 -/
theorem fiber_square :
    ∃ u : Six.space.Y ⟶ plane.closure, IsPullback u Six.space.f π forget ∧
      Nonempty (Cycles.Frames.FrameChange (O1.pull u) (Compactification.O1 (i:=0) firstStage)) := by
  exact Change.square plane fiberPlane forget rfl

#check fiber_square
#print axioms fiber_square

end H4.Stacks433.Two.Universal
end
