import H4EulerSpreadCut
import H4EulerSpreadDimension
import H4EulerFields

/-!
# 基礎体のパラメータ数に等しい超平面の積

次元差をファイバーの局所座標と剰余体の超越次数から計算する。
-/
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
variable {W Z : Scheme.{0}} {F : W ⟶ V}
    {r : T ⟶ A.space.Y} {π : T ⟶ W} {l : Z ⟶ B.space.Y} {ρ : Z ⟶ W}
    (α : IsPullback r π A.space.f (F ≫ₘ j)) (β : IsPullback l ρ B.space.f F)
variable [Fintype ι] (dim : (ResidueHeight.tr (Spec.map (CommRingCat.ofHom φ))).toNat =
    Fintype.card ι)
    [IsIntegral X] [Smooth p] [IsIntegral Y] [Smooth q]
    [Infinite K] [IsIntegral W] [IsIntegral T] [IsIntegral Z]
    [AlgebraicGeometry.IsNoetherian T]
    {w : W ⟶ Spec (.of K)} [Smooth w] [Smooth (π ≫ₘ w)] [Smooth (ρ ≫ₘ w)]

include α β base b dim in
theorem Image.fundamental (u : QuasiProjective (π ≫ₘ w)) :
    ∃ (g : Z ⟶ T) (_ : IsClosedImmersion g), g ≫ₘ π = ρ ∧ g ≫ₘ r = l ≫ₘ C.r ∧
      ∀ (dg : DivisorCriterion g) (m : ℤ),
        (first (A.hyperplane.pull r) u m ^ Fintype.card ι) (prime m (genericPoint T)) =
          properPush g dg m (prime m (genericPoint Z)) := by
  obtain ⟨g,hg,gπ,gr,σ,hσ,cut⟩ := C.cut base b α β
  refine ⟨g,hg,gπ,gr,fun dg m => cut.cycle hσ u (ρ ≫ₘ w) ?_ dg m⟩
  have hx := total_dimension (((covered p).charts A).pull_fields w α)
  have hy := total_dimension (((covered q).charts B).pull_fields w β)
  have h := heights p q d _ base
  rw [hx,hy,h,dim,Nat.add_comm (Fintype.card ι),Nat.add_assoc]

#print axioms Image.fundamental

end H4.Stacks433.EulerGeometry.Spread
end
