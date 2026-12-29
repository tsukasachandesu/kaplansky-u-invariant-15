import H4EulerSixAtlas
import H4EighthLinear
import H4SeedGrTaut

/-!
# 六平面の基底変換行列と射影閉包

先頭座標を固定して残り十五座標に可逆行列を作用させる。
アフィン部分の稠密性から無限遠も含む射を作り、逆行列から同型を得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Matrix
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.LM H4.LM.Bertini H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Homogeneous
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.Two.Six.Local
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open H4.Work.T04.Hyperplane H4.Work.T05.OnFiber.Compactification
attribute [local instance] MvPolynomial.gradedAlgebra Plane.noeth
namespace Rotate

section
variable {T S : Scheme.{0}} (A : Matrix V V Γ(T,⊤))

def turn (s : Family T 15) : Family T 15 :=
  Fin.cons (s 0) (fun i : V => fun t =>
    ∑ j : V, T.presheaf.germ ⊤ t trivial (A i j) * s j.succ t)

theorem turn_same {s w : Family T 15} (e : Same s w) : Same (turn A s) (turn A w) := by
  intro t
  obtain ⟨a,h⟩ := e t
  refine ⟨a,fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact h 0
  | succ i =>
    simp only [turn,Fin.cons_succ,h,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem turn_read (s : Family T 15) (g : S ⟶ T) :
    Homogeneous.read g (turn A s) = turn (A.map g.appTop.hom) (Homogeneous.read g s) := by
  funext i t
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Homogeneous.read,turn,Fin.cons_succ,Matrix.map_apply,map_sum,map_mul]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (· * _) (g.germ_stalkMap_apply ⊤ t trivial (A i j))

theorem turn_row (w : Fin 16 → Γ(T,⊤)) :
    turn A (row w) = row (Fin.cons (w 0) (A *ᵥ (fun j : V => w j.succ))) := by
  funext i t
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp only [turn,Fin.cons_succ,row,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem undo {B : Matrix V V Γ(T,⊤)} (e : B * A = 1) (s : Family T 15) :
    turn B (turn A s) = s := by
  funext i t
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    let g := (T.presheaf.germ ⊤ t trivial).hom
    let v := fun j : V => s j.succ t
    change ((g.mapMatrix B) *ᵥ ((g.mapMatrix A) *ᵥ v)) i = v i
    rw [Matrix.mulVec_mulVec,← map_mul,e,map_one,Matrix.one_mulVec]

theorem spans (ha : IsUnit A.det) {s : Family T 15} (h : Spans s) : Spans (turn A s) := by
  have w : Spans (turn A⁻¹ (turn A s)) := by rw [undo _ (Matrix.nonsing_inv_mul _ ha)]; exact h
  intro t
  obtain ⟨i,hi⟩ := w t
  cases i using Fin.cases with
  | zero => exact ⟨0,hi⟩
  | succ i =>
    rw [turn,Fin.cons_succ] at hi
    obtain ⟨j,_,hj⟩ := IsLocalRing.exists_of_isUnit_sum hi
    exact ⟨j.succ,isUnit_of_mul_isUnit_right hj⟩

variable {K : Type} [Field K] (f : T ⟶ projectiveSpace K 15)
def axes : Fin 16 → (bundle f).Section :=
  Fin.cons (sectionAt f 0) (fun i : V => weighted (A i) (fun j : V => sectionAt f j.succ))

theorem axes_eq : (fun i => (axes A f i).eqn) = turn A (std f) := by
  funext i t
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [axes,Fin.cons_succ,weighted_eqn]
    rfl

theorem regular (i : Fin 16) : (Work.T04.asLine (bundle f)).IsSection (turn A (std f) i) := by
  rw [← axes_eq]
  exact section_line _

#print axioms undo
#print axioms spans
#print axioms regular
end

variable {K L : Type} [Field K] [Field L] (z : Plane K) (w : Plane L)
    (d : z.Y ⟶ w.Y) (A : Matrix V V Γ(z.Y,⊤))

abbrev action := turn (A.map z.projective.appTop.hom) (std z.homogeneous)

theorem base {T : Scheme.{0}} (v : T ⟶ z.closure) :
    Homogeneous.read v (action z A) =
      turn (A.map (v ≫ₘ z.projective).appTop.hom) (std (v ≫ₘ z.homogeneous)) := by
  rw [action,turn_read,std_read,Scheme.Hom.comp_appTop]
  rfl

theorem spans_action (ha : IsUnit A.det) : Spans (action z A) := by
  apply spans _ _ (std_spans _)
  have h := ha.map z.projective.appTop.hom
  rw [RingHom.map_det,RingHom.mapMatrix_apply] at h
  exact h

theorem map (mv : Gr.Moves A z.ground (d ≫ₘ w.ground)) (ha : IsUnit A.det) :
    ∃ r : z.closure ⟶ w.closure, r ≫ₘ w.projective = z.projective ≫ₘ d ∧
      Same (action z A) (std (r ≫ₘ w.homogeneous)) := by
  have hp : z.affine ≫ₘ z.projective = z.π := by
    rw [Plane.affine,Plane.projective,← Category.assoc,Scheme.Hom.toImage_imageι,z.embed_fst]
  have hz : z.affine ≫ₘ z.homogeneous = z.pointAt ≫ₘ Box.ι K := by
    rw [Plane.affine,Plane.homogeneous,← Category.assoc,Scheme.Hom.toImage_imageι,z.embed_snd]
  let M := A.map z.π.appTop.hom
  have h : Contains (z.π ≫ₘ z.ground) (Taut.read z.vector) := by
    rw [z.square.w]
    exact Taut.mem _
  have e : Contains (z.π ≫ₘ d ≫ₘ w.ground) (M *ᵥ Taut.read z.vector) :=
    Gr.Moves.contains (mv.comp z.π) h
  rw [← Category.assoc] at e
  obtain ⟨v,hv,ev⟩ := w.vec_lift (z.π ≫ₘ d) _ e
  obtain ⟨g,⟨hg,eg⟩,_⟩ := classify ((z.projective ≫ₘ d) ≫ₘ w.field)
    (regular _ _) (spans_action z A ha)
  have he : v ≫ₘ w.pointAt ≫ₘ Plane.incl L 0 = z.affine ≫ₘ g := by
    apply hom_ext
    · rw [Category.assoc,Category.assoc,Category.assoc z.affine,hg]
      change v ≫ₘ w.pointAt ≫ₘ Box.ι L ≫ₘ projectiveMap L 15 = _
      rw [w.point_base,← Category.assoc,hv,← Category.assoc z.affine,← Category.assoc,hp]
    have a := eg.base z.affine
    rw [base,hp,hz,std_read] at a
    rw [← Category.assoc]
    refine (chart_row (k:=L) (n:=15) (j:=0) (v ≫ₘ w.pointAt)).trans (Same.trans ?_ a)
    have b := turn_same M (chart_row (k:=K) (n:=15) (j:=0) z.pointAt)
    rw [turn_row] at b
    refine Same.trans ?_ b.symm
    have q : Plane.here (K:=L) (j:=0) (v ≫ₘ w.pointAt) =
        Fin.cons (Plane.here (K:=K) (j:=0) z.pointAt 0)
          (M *ᵥ (fun j : V => Plane.here (K:=K) (j:=0) z.pointAt j.succ)) := by
      funext i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero,Plane.here,Plane.here,Segre.coord_self,Segre.coord_self]
      | succ j =>
        rw [Fin.cons_succ,w.point_read,ev]
        have t : (fun j : V => Plane.here (K:=K) (j:=0) z.pointAt j.succ) = Taut.read z.vector :=
          funext z.point_coord
        rw [t]
    exact (show Same (row (Plane.here (K:=L) (j:=0) (v ≫ₘ w.pointAt))) _ from by rw [q]; exact Same.refl _)
  have := image_dense z.embed
  obtain ⟨r,hr,h⟩ := w.dense_lift (z.projective ≫ₘ d) g hg z.affine v (by rw [← Category.assoc,hp]; exact hv) he
  exact ⟨r,hr,by rw [h]; exact eg⟩

#print axioms map

theorem cancel (d' : w.Y ⟶ z.Y) (B : Matrix V V Γ(w.Y,⊤))
    (back : d ≫ₘ d' = 𝟙 _) (inv : B.map d.appTop.hom * A = 1)
    (r : z.closure ⟶ w.closure) (s : w.closure ⟶ z.closure)
    (hr : r ≫ₘ w.projective = z.projective ≫ₘ d)
    (hs : s ≫ₘ z.projective = w.projective ≫ₘ d')
    (cv : Same (action z A) (std (r ≫ₘ w.homogeneous)))
    (cw : Same (action w B) (std (s ≫ₘ z.homogeneous))) :
    r ≫ₘ s = 𝟙 _ := by
  have h : (r ≫ₘ s) ≫ₘ z.projective = z.projective := by
    rw [Category.assoc,hs,← Category.assoc,hr,Category.assoc,back,Category.comp_id]
  apply z.proj_ext (h.trans (Category.id_comp _).symm)
  rw [Category.id_comp]
  apply hom_ext
  · rw [Category.assoc,z.proj_base,← Category.assoc,h]
  have e := cw.base r
  rw [base,hr,std_read,← Category.assoc] at e
  let C := B.map (z.projective ≫ₘ d).appTop.hom
  have ci : C * A.map z.projective.appTop.hom = 1 := by
    have l := congrArg z.projective.appTop.hom.mapMatrix inv
    rw [map_mul,map_one,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply] at l
    unfold C
    rw [Scheme.Hom.comp_appTop]
    exact l
  have a := (turn_same C cv).trans e
  rw [action,undo _ ci] at a
  exact a.symm

theorem change_frames {r : z.closure ⟶ w.closure}
    (h : Same (action z A) (std (r ≫ₘ w.homogeneous))) (ha : IsUnit A.det) :
    Nonempty (Cycles.Frames.FrameChange (w.O1.pull r) z.O1) := by
  let c := axes (A.map z.projective.appTop.hom) z.homogeneous
  have hc : (fun i => (c i).eqn) = action z A := axes_eq _ _
  rw [Plane.O1,Compactification.bundle_pull]
  refine change_of_sections (sectionAt _) c ?_ ?_
  · rw [hc]
    exact spans_action z A ha
  rw [hc]
  exact h.symm

theorem equivalence (e : z.Y ≅ w.Y) (mv : Gr.Moves A z.ground (e.hom ≫ₘ w.ground))
    (ha : IsUnit A.det) : ∃ u : z.closure ≅ w.closure,
      u.hom ≫ₘ w.projective = z.projective ≫ₘ e.hom ∧
      Nonempty (Cycles.Frames.FrameChange (w.O1.pull u.hom) z.O1) := by
  let B := A⁻¹.map e.inv.appTop.hom
  have hb : IsUnit B.det := by
    have h := (Matrix.isUnit_nonsing_inv_det _ ha).map e.inv.appTop.hom
    rw [RingHom.map_det,RingHom.mapMatrix_apply] at h
    exact h
  have m : Gr.Moves B w.ground (e.inv ≫ₘ z.ground) := by
    have v : Gr.Moves B (e.inv ≫ₘ e.hom ≫ₘ w.ground) (e.inv ≫ₘ z.ground) :=
      Gr.Moves.comp (Gr.Moves.reverse mv A⁻¹ (Matrix.nonsing_inv_mul _ ha)) e.inv
    rw [e.inv_hom_id_assoc] at v
    exact @v
  have ba : B.map e.hom.appTop.hom * A = 1 := by
    have b : B.map e.hom.appTop.hom = A⁻¹ := by
      change A⁻¹.map (e.hom ≫ₘ e.inv).appTop.hom = _
      rw [e.hom_inv_id,Scheme.Hom.id_appTop]
      rfl
    rw [b,Matrix.nonsing_inv_mul _ ha]
  have ab : A.map e.inv.appTop.hom * B = 1 := by
    have a := congrArg e.inv.appTop.hom.mapMatrix (Matrix.mul_nonsing_inv _ ha)
    rw [map_mul,map_one] at a
    exact a
  obtain ⟨r,hr,cr⟩ := map z w e.hom A mv ha
  obtain ⟨s,hs,cs⟩ := map w z e.inv B m hb
  exact ⟨⟨r,s,cancel z w _ _ _ _ e.hom_inv_id ba r s hr hs cr cs,
    cancel w z _ _ _ _ e.inv_hom_id ab s r hs hr cs cr⟩,hr,change_frames z w A cr ha⟩

#print axioms equivalence

end Rotate
end H4.Stacks433.Two.Six.Local
end
