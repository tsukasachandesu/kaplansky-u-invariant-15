import H4Eq9Newton
import H4EulerSpreadRestriction
import H4EulerSpreadBundle

/-! # 式 (9)　射影束と開の合成に沿った二つの射影化の移送 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.Work.T06 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] [CharZero k] {V : Scheme.{0}} {p : V ⟶ Spec (.of k)}

structure Place (p : V ⟶ Spec (.of k)) where
  X : Scheme.{0}
  t : X ⟶ Spec (.of k)
  g : X ⟶ V
  eq : g ≫ₘ p = t
  [integral : IsIntegral X]
  [smooth : Smooth t]
  [compact : QuasiCompact t]
  [noeth : AlgebraicGeometry.IsNoetherian X]
  qp : QuasiProjective t

attribute [instance] Place.integral Place.smooth Place.compact Place.noeth

structure Lift (A : Source p) (S : Place p) where
  space : Source S.t
  [smooth : Smooth space.f]
  [gi : GeometricallyIntegral space.f]
  top : space.Y ⟶ A.Y
  sq : IsPullback top space.f A.f S.g

attribute [instance] Lift.smooth Lift.gi

variable {S : Place p} {A : Source p} (a : Lift A S)
    (B : Source S.t) [Smooth B.f] [GeometricallyIntegral B.f] (U : B.Y.Opens)

abbrev Lift.op (H : Line A.Y) (i : ℕ) := momAt 0 a.space (H.pull a.top) i

abbrev readOpen : CH S.X 0 →+ CH U 0 := (openChow U.ι 0).comp (pullB B 0)

omit [CharZero k] in
theorem nonempty_open {x y : CH S.X 0} (ne : x ≠ y) (inj : Function.Injective (readOpen B U)) :
    Nonempty U := by
  by_contra h
  have t : AddMonoidHom.id (CH U 0) = 0 := ext_prime (fun u => (h ⟨u⟩).elim)
  have z (x : CH S.X 0) : readOpen B U x = 0 := DFunLike.congr_fun t _
  exact ne (inj ((z x).trans (z y).symm))

/-- Keep the square with the original bundle, not just the preceding one. -/
theorem Lift.move (T : Place p) (g : T.X ⟶ S.X) (eg : g ≫ₘ S.g = T.g) (et : g ≫ₘ S.t = T.t)
    (f : CH S.X 0 →+ CH T.X 0)
    (transport : ∀ (D : Source T.t) [Smooth D.f] [GeometricallyIntegral D.f]
       (u : D.Y ⟶ a.space.Y), IsPullback u D.f a.space.f g →
       ∀ L i x, f (momAt 0 a.space L i x) = momAt 0 D (Line.pull u L) i (f x)) :
    ∃ b : Lift A T, ∀ H i x, f (a.op H i x) = b.op H i (f x) := by
  have w : g ≫ₘ S.t = T.t ≫ₘ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    rw [et]; change _ = _ ≫ₘ Spec.map (𝟙 _); simp
  let D := Spread.bundle a.space g w T.qp
  let u := Spread.top a.space g w T.qp
  have sq : IsPullback u D.f a.space.f g := Spread.sq a.space g w T.qp
  have total := sq.paste_horiz a.sq
  rw [eg] at total
  let b : Lift A T := ⟨D,u ≫ₘ a.top,total⟩
  refine ⟨b,fun H i x => ?_⟩
  change _ = momAt 0 D (Line.pull (u ≫ₘ a.top) H) i _
  rw [Line.pull_comp]
  exact transport D u sq _ i x

def fullPlace : Place p where
  X := B.Y
  t := B.f ≫ₘ S.t
  g := B.f ≫ₘ S.g
  eq := by simp [Category.assoc,S.eq]
  noeth := source_noetherian S.t B
  qp := B.qp

variable [Nonempty U]

def nextPlace : Place p where
  X := U
  t := U.ι ≫ₘ B.f ≫ₘ S.t
  g := U.ι ≫ₘ B.f ≫ₘ S.g
  eq := by simp [Category.assoc,S.eq]
  integral := by infer_instance
  smooth := by infer_instance
  compact := by
    have := source_noetherian S.t B
    infer_instance
  noeth := by
    have := source_noetherian S.t B
    have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace U.ι
    exact AlgebraicGeometry.IsNoetherian.mk
  qp := by
    obtain ⟨n,i,hi,e⟩ := B.qp
    exact ⟨n,U.ι ≫ₘ i,inferInstance,by rw [Category.assoc,e]⟩

theorem Lift.advance : ∃ b : Lift A (nextPlace B U),
    ∀ (H : Line A.Y) (i : ℕ) (x : CH S.X 0),
      readOpen B U (a.op H i x) = b.op H i (readOpen B U x) := by
  have := source_noetherian S.t B
  obtain ⟨b,h⟩ := a.move (fullPlace B) B.f rfl rfl (pullB B 0)
    (fun D _ _ _ sq L => moment_pull_at 0 (g := B.f) rfl a.space D L sq)
  have : AlgebraicGeometry.IsNoetherian U := (nextPlace B U).noeth
  obtain ⟨c,h'⟩ := b.move (nextPlace B U) U.ι rfl rfl (openChow U.ι 0)
    (fun D _ _ _ sq L => Spread.moment_open b.space D sq L 0)
  exact ⟨c,fun H i x => (congrArg (openChow U.ι 0) (h H i x)).trans (h' H i _)⟩

#print axioms nonempty_open
#print axioms Lift.move
#print axioms nextPlace
#print axioms Lift.advance
end H4.Stacks433.Eq9
end
