import H4EulerEnvelopeAtlas

/-! # 射影閉包への元の束の開埋め込み -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Matrix
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Homogeneous H4.Work.T04.Hyperplane
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Envelope
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000
variable {k : Type} [Field k] {m n r : ℕ} {X Y S T Z D : Scheme.{0}}
open H4.Work.T05.OnFiber.Compactification
namespace Packet
attribute [local instance] Packet.noeth Packet.reduced MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] (z : Packet K n)
variable {u : S ⟶ z.Y} (c : z.Chart r u)

abbrev place := pullback z.field (incl (n:=n) K 0 ≫ₘ projectiveMap K n)
abbrev left : place z ⟶ z.Y := pullback.fst _ _
abbrev right : place z ⟶ Spec (.of (Segre.RingAt (m:=n) K 0)) := pullback.snd _ _
abbrev tab : z.X ⟶ place z := pullback.lift z.π (pointAt z) (point_base z).symm
def patchMap : place z ⟶ pullback z.field (projectiveMap K n) :=
  pullback.lift (left z) (right z ≫ₘ incl (n:=n) K 0) (by rw [Category.assoc]; exact pullback.condition)

theorem patch_open : IsOpenImmersion (patchMap z) := by
  have outer : IsPullback (patchMap z ≫ₘ ambient z) (right z) z.field
      (incl (n:=n) K 0 ≫ₘ projectiveMap K n) := by
    rw [show (patchMap z ≫ₘ ambient z) = left z from pullback.lift_fst ..]
    exact IsPullback.of_hasPullback _ _
  have sq : IsPullback (patchMap z) (right z) (second z) (incl (n:=n) K 0) :=
    outer.of_right (pullback.lift_snd ..) (IsPullback.of_hasPullback z.field (projectiveMap K n))
  exact MorphismProperty.of_isPullback sq.flip
    (inferInstanceAs (IsOpenImmersion (incl (n:=n) K 0)))

theorem patch_tab : tab z ≫ₘ patchMap z = embed z := by
  apply pullback.hom_ext
  · rw [Category.assoc,patchMap,pullback.lift_fst]
    exact (pullback.lift_fst ..).trans (embed_fst z).symm
  rw [Category.assoc,patchMap,pullback.lift_snd,← Category.assoc]
  rw [show tab z ≫ₘ right z = pointAt z from pullback.lift_snd ..]
  exact (embed_snd z).symm

theorem chart_ext (C : z.Chart r u) (b : T ⟶ S) (x y : T ⟶ z.X)
    (ex : x ≫ₘ z.π = b ≫ₘ u) (ey : y ≫ₘ z.π = b ≫ₘ u)
    (e : x.appTop.hom ∘ z.v = y.appTop.hom ∘ z.v) : x = y := by
  obtain ⟨w,hw⟩ := C.coords b y ey
  exact (C.realizes b w).unique ⟨ex,e.trans hw.symm⟩ ⟨ey,hw.symm⟩

theorem tab_chart (C : z.Chart r u) {W : Scheme.{0}} (j : W ⟶ place z) [IsOpenImmersion j]
    (h : W ⟶ S) (he : j ≫ₘ left z = h ≫ₘ u) :
    IsImmersion (pullback.snd (tab z) j) := by
  let p := pullback.fst (tab z) j
  let q := pullback.snd (tab z) j
  have eq : p ≫ₘ tab z = q ≫ₘ j := pullback.condition
  have hp : p ≫ₘ z.π = (q ≫ₘ h) ≫ₘ u := by
    rw [Category.assoc,← he,← Category.assoc,← eq,Category.assoc,
      show tab z ≫ₘ left z = z.π from pullback.lift_fst ..]
  let w := fun i : Fin n => here (n:=n) (j:=0) (j ≫ₘ right z) i.succ
  have hw : q.appTop.hom ∘ w = p.appTop.hom ∘ z.v := by
    funext i
    change q.appTop (here (n:=n) (j:=0) (j ≫ₘ right z) i.succ) = p.appTop.hom (z.v i)
    rw [here,← Segre.coord_comp,← Category.assoc,← eq,Category.assoc,
      show tab z ≫ₘ right z = pointAt z from pullback.lift_snd ..]
    exact point_read z p i
  obtain ⟨a,⟨ha,ea⟩,_⟩ := C.realizes h ((C.L.map h.appTop.hom) *ᵥ w)
  have qa : q ≫ₘ a = p := by
    apply chart_ext z C _ _ _ _ hp
    · change q.appTop.hom ∘ (a.appTop.hom ∘ z.v) = _
      rw [ea,read_vector,read_vector,hw,vector_fixed z C _ _ hp]
    rw [Category.assoc,ha,Category.assoc]
  have : IsImmersion (q ≫ₘ a) := by rw [qa]; unfold p; infer_instance
  exact IsImmersion.of_comp q a

theorem embeds (𝒰 : Scheme.OpenCover.{0} z.Y) (H : ∀ i, z.Chart r (𝒰.f i)) :
    IsImmersion (embed z) := by
  have : IsImmersion (tab z) := by
    apply IsZariskiLocalAtTarget.of_openCover (𝒰.pullback₁ (left z))
    intro i
    exact tab_chart z (H i) (pullback.fst (left z) (𝒰.f i))
      (pullback.snd (left z) (𝒰.f i)) pullback.condition
  rw [← patch_tab]
  have := patch_open z
  infer_instance

theorem opened (𝒰 : Scheme.OpenCover.{0} z.Y) (H : ∀ i, z.Chart r (𝒰.f i)) :
    IsOpenImmersion (affine z) := by
  have := embeds z 𝒰 H
  unfold affine
  infer_instance

#print axioms opened

end Packet

end H4.Stacks433.EulerGeometry.Envelope
end
