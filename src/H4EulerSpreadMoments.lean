import H4EulerSpreadSample
import H4EulerChern
import H4EulerBase
import H4HironakaIAS

/-! # 射影束のモーメントの指数を変換する公式 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Work.T06 Hironaka H4.Stacks433.Cotangent H4.Stacks433.Cotangent.ClosedLift
variable {ι : Type} {φ : k →+* K} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of K)}
    {d : Y ⟶ X} [IsPreimmersion d] [Flat d]
    {s : P ⟶ Spec (.of k)} {t : V ⟶ Spec (.of K)} {i : P ⟶ X} {e : V ⟶ Y} {j : V ⟶ P}
open scoped Classical
variable {A : Projectivization p s i} {B : Projectivization q t e} (C : Image A B d j)
variable (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))
    (b : Parameters k φ ι)
variable [Fintype ι] (dim : (ResidueHeight.tr (Spec.map (CommRingCat.ofHom φ))).toNat =
    Fintype.card ι) [IsIntegral X] [Smooth p] [IsIntegral Y] [Smooth q]
    [CharZero K] [Smooth t] [AlgebraicGeometry.IsNoetherian V]
    (u : QuasiProjective t)
    (D : Source t) [Smooth D.f] [GeometricallyIntegral D.f]
    {a : D.Y ⟶ A.space.Y} (sq : IsPullback a D.f A.space.f j)

include C base b dim sq in
omit [AlgebraicGeometry.IsNoetherian V] in
theorem Image.over_source (W : Source t) (m : ℤ) (n : ℕ) :
    letI := source_noetherian t W
    momAt m (crossed D W) ((A.hyperplane.pull a).pull (across D W))
        (n + Fintype.card ι) (prime m (genericPoint W.Y)) =
      momAt m (crossed B.space W) (B.hyperplane.pull (across B.space W))
        n (prime m (genericPoint W.Y)) := by
  have := source_noetherian t W
  have := source_noetherian _ (crossed D W)
  have := source_noetherian _ (crossed B.space W)
  have H := C.sample base b ((across_square D W).paste_horiz sq) (across_square B.space W)
    dim (crossed D W).qp (crossed B.space W).qp (Work.T03.descend _ _) (Work.T03.descend _ _) m n
  rw [Line.pull_comp] at H
  change sendAt m (crossed D W) ((c₁ (crossed D W) m _ ^ (n + Fintype.card ι))
    (flatPull (crossed D W).f m (prime m (genericPoint W.Y)))) =
    sendAt m (crossed B.space W) ((c₁ (crossed B.space W) m _ ^ n)
      (flatPull (crossed B.space W).f m (prime m (genericPoint W.Y))))
  rw [flatPull_top,flatPull_top]
  exact H

omit [CharZero K] [Smooth t] [AlgebraicGeometry.IsNoetherian V] in
theorem model_degree (R : Resolution t) (x : V) :
    residueDegree (R.model x).f (genericPoint (R.model x).Y) = 1 := by
  let _ := ((R.model x).f.residueFieldMap (genericPoint (R.model x).Y)).hom.toAlgebra
  exact Module.finrank_of_bijective_algebraMap (R.birational x)

include C base b dim sq u in
theorem Image.moments [QuasiCompact t] (m : ℤ) (n : ℕ) :
    momAt m D (A.hyperplane.pull a) (n + Fintype.card ι) = momAt m B.space B.hyperplane n := by
  apply ext_prime
  intro x
  let R := IAS.resolution t u
  let W := R.model x
  have := source_noetherian t W
  let δ := Work.T03.descend t W
  have hx : properPush W.f δ m (prime m (genericPoint W.Y)) = prime m x :=
    (push_one_at m W.f δ _ (model_degree R x)).trans (congrArg (prime m) (R.image x))
  rw [← hx,← moment_change_at m rfl D (crossed D W) _ δ (across_square D W),
    ← moment_change_at m rfl B.space (crossed B.space W) _ δ (across_square B.space W),
    C.over_source base b dim D sq W m n]

#print axioms Image.moments

end H4.Stacks433.EulerGeometry.Spread
end
