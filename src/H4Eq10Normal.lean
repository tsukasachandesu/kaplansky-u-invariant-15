import H4Eq10Support
import H4TowerPlaneSpeed
import H4TowerPlaneDirection
import H4EulerModels

/-! # 余接射影化の比較。閉埋め込みの外で微分が生成することを使う。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
open Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open Cotangent H4.LM.Bertini
variable {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsIntegral Y] [Smooth p] [Smooth q]
    [AlgebraicGeometry.IsNoetherian Y]
    {i : Y ⟶ X} [IsClosedImmersion i]
    (A : Projectivization p p (𝟙 X)) (B : Projectivization q q (𝟙 Y))
    (D : Projectivization p q i)

include A in
theorem normal_moments {n : ℕ} (qp : QuasiProjective q) (base : CategoryStruct.comp i p = q)
    (dim : (Order.height (genericPoint X)).toNat = (Order.height (genericPoint Y)).toNat + n)
    {L : Line X} {x s : Family X n}
    (hx : ∀ a, L.IsSection (x a)) (hs : ∀ a, L.IsSection (s a))
    (gx : Spans (Homogeneous.read i x)) (eqs : Equations i s) (orth : Polar.form x s = 0)
    (b : Bound n (first (L.pull i) qp 8) (prime 8 (genericPoint Y))) (l : ℕ) :
    segAt 8 B l (prime 8 (genericPoint Y)) =
    whitneySum (segAt 8 D) (normal (first (L.pull i) qp 8)) l (prime 8 (genericPoint Y)) := by
  obtain ⟨C⟩ := comparison_over A D i (Category.comp_id _).symm
  obtain ⟨r,hr,pr,ind,hc⟩ := ClosedLift.embedding i base A B
  have cu : IsClosedImmersion C.r := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) C.square.flip (inferInstanceAs (IsClosedImmersion i))
  let j := C.square.lift r B.space.f pr
  have hj : CategoryStruct.comp j C.r = r := C.square.lift_fst ..
  have he : CategoryStruct.comp j D.space.f = B.space.f := C.square.lift_snd ..
  have : IsClosedImmersion j := by
    have : IsClosedImmersion (CategoryStruct.comp j C.r) := by rw [hj]; infer_instance
    exact IsClosedImmersion.of_comp j C.r
  have frame : Nonempty (Cycles.Frames.FrameChange (frames B.hyperplane)
      (frames ((A.hyperplane.pull C.r).pull j))) := by
    rw [← Line.pull_comp,hj];exact hc
  let ρ := CategoryStruct.comp C.r A.space.f
  have zero (a) (z) : EulerGeometry.read ρ (s a) z = 0 := by
    unfold ρ
    rw [C.proj_eq,EulerGeometry.read_comp,
      show EulerGeometry.read i (s a) (D.space.f z)=0 from eqs.zero _ a,map_zero]
  have span : Spans (Homogeneous.read ρ x) := by
    unfold ρ
    rw [C.proj_eq,Homogeneous.read_comp];exact gx.base D.space.f
  have hchart := ((covered p).charts A).pull_line C.square base
  rw [dim] at hchart
  have pull : (L.pull i).pull D.space.f = L.pull ρ := by
    rw [← Line.pull_comp,← C.proj_eq]
  have hz := Eq10.orthogonal_moments D.space B.space (A.hyperplane.pull C.r) B.hyperplane
    j he frame hchart ((covered q).charts B) qp (L.pull i) b
    (x:=Homogeneous.read ρ x) (z:=fun a ↦ EulerGeometry.read C.r (speed A (s a)))
    (by rw [pull]; exact fun a ↦ section_read (hx a) ρ) span
    (by rw [pull]; exact fun a ↦ speed_regular A C.r (hs a) (zero a))
    (speed_orthogonal A C.r orth zero)
    (outside base eqs pr ind C.proj_eq j hj) l
  have eq : segAt 8 D = seriesAt 8 D.space (A.hyperplane.pull C.r)
      ((Order.height (genericPoint Y)).toNat + n) := by
    funext k
    rw [segAt,seriesAt,seriesAt,dim,comparison_moment 8 C]
  rw [eq];exact hz

#print axioms normal_moments
end H4.Stacks433.Eq10
end
