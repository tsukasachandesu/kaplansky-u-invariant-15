import H4TowerPerpTransport
import H4TowerPerpSix

/-! # 各ファイバーで一次形式が零でない開集合

台は B の上の切断が単元である開集合の像の補集合。
開集合が空でも結論は同じで、点ごとの非消滅の仮定を要しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.LM.Bertini H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
open H4.Stacks433.Homogeneous H4.Generic.IncidenceChart H4.Stacks433.Two.Six.Local
open H4.Stacks433.Two.Ground
namespace H4.Stacks433.Perp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 760000
variable {k : Type} [Field k] [CharZero k] {X Y T : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (q : QuasiProjective p) (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]

private theorem unit_open {L : Line Y} {s : Values Y} (h : L.IsSection s) :
    IsOpen {y : Y | IsUnit (s y)} := by
  refine isOpen_iff_forall_mem_open.mpr fun y hy => ?_
  obtain ⟨U,hu,t,ht⟩ := h y
  refine ⟨Y.basicOpen t,?_,(Y.basicOpen t).isOpen,?_⟩
  · intro z hz
    have hz' := Y.basicOpen_le t hz
    have a := (Y.mem_basicOpen t z hz').mp hz
    rw [ht z hz'] at a
    exact isUnit_of_mul_isUnit_left a
  · apply (Y.mem_basicOpen t y hu).mpr
    rw [ht y hu]
    exact (show IsUnit (s y) from hy).mul (Units.isUnit _)

variable {g : X ⟶ Gr.ground} {a : B.Y ⟶ space.Y}
    (sq : IsPullback a B.f space.f g) (c : Fiber.Charts p B.f (frames (line.pull a)) 5)
    {L : Line X} {v : Family X 14} (hv : ∀ i, L.IsSection (v i))
include sq c hv

theorem on_active (U : X.Opens)
    (onU : ∀ x ∈ U, ∃ y, B.f y = x ∧ IsUnit (evalLine plane B.f a v y))
    (m : ℤ) (z : CH X m) :
    openChow U.ι m (topAction q B (line.pull a) L m z) = 0 := by
  by_cases emp : Nonempty U
  case neg =>
    have e : openChow U.ι m = 0 := by
      apply ext_prime
      intro x
      exact openChow_boundary _ _ fun ⟨u,_⟩ => emp ⟨u⟩
    rw [e]
    rfl
  let b := pullback.fst B.f U.ι
  let d := pullback.snd B.f U.ι
  let t := CategoryStruct.comp U.ι p
  have act : Active d (EulerGeometry.read b (evalLine plane B.f a v)) := by
    intro u
    obtain ⟨y,hy,ey⟩ := onU (U.ι u) u.property
    obtain ⟨w,hw,hw'⟩ := Scheme.Pullback.exists_preimage_pullback y u hy
    refine ⟨w,hw',?_⟩
    exact (show IsUnit (evalLine plane B.f a v (b w)) by rw [show b w = y from hw];exact ey).map _
  have : Nonempty ↥(pullback B.f U.ι : Scheme.{0}) := ⟨(act emp.some).choose⟩
  have : AlgebraicGeometry.IsNoetherian (U : Scheme) := Diagonal.noeth t
  have : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  have qp : QuasiProjective t := by
    obtain ⟨n,i,hi,e⟩ := q
    exact ⟨n,CategoryStruct.comp U.ι i,inferInstance,by rw [Category.assoc,e]⟩
  have w : CategoryStruct.comp b (CategoryStruct.comp B.f p) = CategoryStruct.comp d t := by
    unfold t b d
    rw [← Category.assoc,pullback.condition,Category.assoc]
  let D : Source t := {
    Y := pullback B.f U.ι, f := d
    integral := isIntegral_of_isOpenImmersion b
    qp := by
      obtain ⟨n,i,hi,e⟩ := B.qp
      exact ⟨n,CategoryStruct.comp b i,inferInstance,by rw [Category.assoc,e,w]⟩ }
  have : Smooth D.f := inferInstanceAs (Smooth d)
  have : GeometricallyIntegral D.f := inferInstanceAs (GeometricallyIntegral d)
  have pb : IsPullback b D.f B.f U.ι := IsPullback.of_hasPullback B.f U.ι
  have ch := c.pull_line pb (show CategoryStruct.comp U.ι p = t from rfl)
  rw [← Line.pull_comp] at ch
  rw [eval_base plane B.f a v U.ι] at act
  have e := vanishing qp D (pb.paste_horiz sq) ch (fun i => section_read (hv i) U.ι) act m
  rw [top_open q B qp D pb _ _ c rfl,← Line.pull_comp,topAction,e]
  rfl

theorem active_open :
    ∃ U : X.Opens,
      (∀ x : X, x ∈ U ↔ ∃ y, B.f y = x ∧ IsUnit (evalLine plane B.f a v y)) ∧
      ∀ m z, openChow U.ι m (topAction q B (line.pull a) L m z) = 0 := by
  have hs : ((line.pull a).tensor (L.pull B.f)).IsSection (evalLine plane B.f a v) :=
    Polar.regular (fun i => section_read (hv i) B.f)
      (fun i => section_read (packet_regular plane i.succ) a)
  let U : X.Opens := ⟨_,B.f.isOpenMap _ (unit_open hs)⟩
  have e (x : X) : x ∈ U ↔ ∃ y, B.f y = x ∧ IsUnit (evalLine plane B.f a v y) := by
    change (∃ y, IsUnit (evalLine plane B.f a v y) ∧ B.f y = x) ↔ _
    simp only [and_comm]
  exact ⟨U,e,on_active q B sq c hv U (fun x => (e x).mp)⟩

#print axioms on_active
#print axioms active_open
end H4.Stacks433.Perp
end
