import H4EulerGraph
import H4D5Frames

/-!
# 任意係数での超平面の順像と基底変換

同じカルテジアン正方形上で、固有順像と滑らかな引き戻しを比較する。
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable (m : ℤ)

section
variable {k : Type} [Field k] [Infinite k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [LocallyOfFiniteType p] [LocallyOfFiniteType q]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    {g : Y ⟶ X} [IsProper g] (e : (g ≫ₘ p) = q)
    (A : Source p) (C : Source q) [Smooth A.f] [GeometricallyIntegral A.f]
    [Smooth C.f] [GeometricallyIntegral C.f] (L : Line A.Y)
    (desc : DivisorCriterion g)

private def squareSource {j : C.Y ⟶ A.Y} (sq : IsPullback j C.f A.f g) :
    Source (A.f ≫ₘ p) := by
  have : IsProper j := MorphismProperty.of_isPullback sq.flip inferInstance
  have b : (j ≫ₘ A.f ≫ₘ p) = C.f ≫ₘ q := by rw [← Category.assoc,sq.w,Category.assoc,e]
  exact {
    Y := C.Y, f := j
    smooth := by rw [b]; infer_instance
    compact := by rw [b]; infer_instance
    qp := by rw [b]; exact C.qp }

include e in
theorem moment_change_at {j : C.Y ⟶ A.Y} (sq : IsPullback j C.f A.f g) (d : ℕ) (x : CH Y m) :
    properPush g desc m (momAt m C (L.pull j) d x) =
      momAt m A L d (properPush g desc m x) := by
  have := source_noetherian p A
  have := source_noetherian q C
  let J := squareSource e A C sq
  have : IsProper j := inferInstanceAs (IsProper J.f)
  let dj : DivisorCriterion j := Work.T03.descend _ J
  let da := Work.T03.descend p A
  let dc := Work.T03.descend q C
  have comp (y : CH C.Y m) : properPush g desc m (properPush C.f dc m y) =
      properPush A.f da m (properPush j dj m y) := by
    have h : properPush (C.f ≫ₘ g) (dc.comp C.f g desc) m =
        properPush (j ≫ₘ A.f) (dj.comp j A.f da) m := by simp only [sq.w]
    rw [properPush_comp C.f g dc desc,properPush_comp j A.f dj da] at h
    exact DFunLike.congr_fun h y
  have same : c₁ C m (L.pull j) = c₁ J m (L.pull J.f) := same_first_at m C.qp J.qp _
  have cut (n : ℕ) (y : CH C.Y m) :
      properPush j dj m ((c₁ C m (L.pull j) ^ n) y) =
        (c₁ A m L ^ n) (properPush j dj m y) := by
    rw [same]
    exact send_power m J A.qp L n y
  change properPush g desc m (properPush C.f dc m
    ((c₁ C m (L.pull j) ^ d) (flatPull C.f m x))) =
    properPush A.f da m ((c₁ A m L ^ d) (flatPull A.f m (properPush g desc m x)))
  rw [comp,cut,base_change sq.flip desc dj]

include e in
theorem moment_pull_at [Smooth g] [GeometricallyIntegral g] {j : C.Y ⟶ A.Y}
    (sq : IsPullback j C.f A.f g) (d : ℕ) (x : CH X m) :
    flatPull g m (momAt m A L d x) = momAt m C (L.pull j) d (flatPull g m x) := by
  have := source_noetherian p A
  have := source_noetherian q C
  have : Smooth j := MorphismProperty.of_isPullback sq.flip inferInstance
  have : GeometricallyIntegral j := MorphismProperty.of_isPullback sq.flip inferInstance
  let J := squareSource e A C sq
  have : Smooth J.f := inferInstanceAs (Smooth j)
  have : GeometricallyIntegral J.f := inferInstanceAs (GeometricallyIntegral j)
  have same : c₁ C m (L.pull j) = c₁ J m (L.pull J.f) := same_first_at m C.qp J.qp _
  have t : (flatPull C.f m).comp (flatPull g m) = (flatPull j m).comp (flatPull A.f m) := by
    apply ext_prime
    intro y
    simp only [AddMonoidHom.comp_apply,flatPull_prime]
    apply congrArg (prime m)
    have h (z : C.Y) : z ≤ Flag.liftPoint C.f (Flag.liftPoint g y) ↔
        z ≤ Flag.liftPoint j (Flag.liftPoint A.f y) := by
      rw [Flag.le_lift,Flag.le_lift,Flag.le_lift,Flag.le_lift,
        ← Scheme.Hom.comp_apply,← sq.w,Scheme.Hom.comp_apply]
    exact (Specializes.antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)).eq
  have u : flatPull C.f m (flatPull g m x) = flatPull j m (flatPull A.f m x) :=
    DFunLike.congr_fun t x
  change flatPull g m (properPush A.f (Work.T03.descend _ A) m
    ((c₁ A m L ^ d) (flatPull A.f m x))) = properPush C.f (Work.T03.descend _ C) m
      ((c₁ C m (L.pull j) ^ d) (flatPull C.f m (flatPull g m x)))
  rw [base_change sq _ (Work.T03.descend _ C),u,same]
  exact congrArg (properPush C.f _ m) (pull_power m J A.qp L d _)

end

section
variable {k : Type} [Field k] [Infinite k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]
    (A B : Source p) [Smooth A.f] [GeometricallyIntegral A.f]
    [Smooth B.f] [GeometricallyIntegral B.f] (L : Line A.Y) (H : Line B.Y)

theorem moment_line_at (q : QuasiProjective p) (l : Line X) (d : ℕ) :
    Commute (first l q m) (momAt m A L d) := by
  have := source_noetherian p A
  have e : Commute (c₁ A m (l.pull A.f)) (c₁ A m L ^ d) :=
    (first_commute A.qp m _ _).pow_right _
  apply AddMonoidHom.ext
  intro x
  change first l q m (sendAt m A ((c₁ A m L ^ d) (pullB A m x))) =
    sendAt m A ((c₁ A m L ^ d) (pullB A m (first l q m x)))
  rw [Euler.pull_first q A,← show ∀ y, sendAt m A (c₁ A m (l.pull A.f) y) =
      first l q m (sendAt m A y) from fun y => send_power m A q l 1 y]
  exact congrArg (sendAt m A) (DFunLike.congr_fun e.eq _)

theorem moments_commute (i j : ℕ) : Commute (momAt m A L i) (momAt m B H j) := by
  have := source_noetherian p A
  let R := front A B
  let u := prod₂ A B
  have : Smooth R.f := inferInstanceAs (Smooth (pullback.fst A.f B.f))
  have : GeometricallyIntegral R.f := inferInstanceAs (GeometricallyIntegral (pullback.fst A.f B.f))
  have sq : IsPullback u R.f B.f A.f := (IsPullback.of_hasPullback A.f B.f).flip
  let T := momAt m R (H.pull u) j
  have h : Commute (c₁ A m L ^ i) T := (moment_line_at m R (H.pull u) A.qp L j).pow_left _
  apply AddMonoidHom.ext
  intro x
  change sendAt m A ((c₁ A m L ^ i) (flatPull A.f m (momAt m B H j x))) =
    momAt m B H j (properPush A.f (Work.T03.descend _ A) m
      ((c₁ A m L ^ i) (flatPull A.f m x)))
  rw [moment_pull_at m rfl B R H sq,
    ← moment_change_at m rfl B R H (Work.T03.descend _ A) sq]
  exact congrArg (sendAt m A) (DFunLike.congr_fun h.eq _)

end

open Cotangent

section
variable {k : Type} [Field k] [Infinite k] {X Y S T : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {s : S ⟶ Spec (.of k)} {t : T ⟶ Spec (.of k)}
    [LocallyOfFiniteType s] [LocallyOfFiniteType t]
    [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsNoetherian T]
    {i : S ⟶ X} {j : T ⟶ Y} {b : Y ⟶ X} {g : T ⟶ S}
    {A : Projectivization p s i} {B : Projectivization q t j} (c : Comparison A B b g)

include c in
omit [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian S] in
theorem comparison_moment (n : ℕ) :
    momAt m B.space B.hyperplane n = momAt m B.space (A.hyperplane.pull c.r) n := by
  have := source_noetherian _ B.space
  have e : c₁ B.space m B.hyperplane = c₁ B.space m (A.hyperplane.pull c.r) := by
    obtain ⟨u⟩ := c.change
    apply ext_prime
    intro x
    unfold c₁ Work.T06.first
    rw [Work.T04.first_prime,Work.T04.first_prime]
    exact (Frames.firstPrime_invariant _ u m x).symm
  rw [momAt,momAt,e]

include c in
theorem comparison_pull [Smooth g] [GeometricallyIntegral g] [IsProper g] (e : g ≫ₘ s = t)
    (n : ℕ) (x : CH S m) :
    flatPull g m (momAt m A.space A.hyperplane n x) =
      momAt m B.space B.hyperplane n (flatPull g m x) := by
  rw [comparison_moment m c]
  exact moment_pull_at m e _ _ _ c.square n x

end

#print axioms moment_change_at
#print axioms moment_pull_at
#print axioms moments_commute
#print axioms comparison_pull

theorem comparison_same {k : Type} [Field k] [Infinite k] {X Y S : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {s : S ⟶ Spec (.of k)} [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian S]
    {i : S ⟶ X} {j : S ⟶ Y} {b : Y ⟶ X}
    {A : Projectivization p s i} {B : Projectivization q s j} (c : Comparison A B b (𝟙 S))
    (n : ℕ) :
    momAt m B.space B.hyperplane n = momAt m A.space A.hyperplane n := by
  rw [comparison_moment m c]
  apply AddMonoidHom.ext
  intro x
  have h := moment_change_at m (Category.id_comp s) A.space B.space A.hyperplane
    divisorCriterion_id c.square n x
  rw [properPush_id] at h
  exact h

#print axioms comparison_same

end H4.Stacks433.EulerGeometry
end
