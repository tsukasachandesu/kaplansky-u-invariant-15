import H4EulerSpreadBundle
import H4EulerSpreadMoments
import H4EulerSpreadRestriction

/-!
# 基礎体の違いを含む Segre 作用と Chern 作用の自然性

相対方向への制限で失う超平面の本数が Segre 作用の指数の差に一致する。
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
open Low
variable {A : Projectivization p s i} {B : Projectivization q t e} (C : Image A B d j)
variable (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))
    (b : Parameters k φ ι)
variable [Fintype ι] (dim : (ResidueHeight.tr (Spec.map (CommRingCat.ofHom φ))).toNat =
    Fintype.card ι) [IsIntegral X] [Smooth p] [IsIntegral Y] [Smooth q]
    [Infinite k] [CharZero K] [IsIntegral V] [Smooth t] [QuasiCompact t]
    [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian P]
    [AlgebraicGeometry.IsNoetherian V] [IsPreimmersion j] [Flat j]
    (w : j ≫ₘ s = t ≫ₘ Spec.map (CommRingCat.ofHom φ)) (u : QuasiProjective t)
    (na : PrincipalNorm A.space.f) (nb : PrincipalNorm B.space.f)

include C base b dim w u in
theorem Image.segre (n : ℕ) (z : CH P 8) :
    openChow j 8 (segreT A na n z) = segreT B nb n (openChow j 8 z) := by
  let D := bundle A.space j w u
  have h := heights p q d _ base
  have e : (Order.height (genericPoint X)).toNat + n =
      (Order.height (genericPoint Y)).toNat + n + Fintype.card ι := by omega
  change openChow j 8 (momAt 8 A.space A.hyperplane
    ((Order.height (genericPoint X)).toNat + n) z) =
    momAt 8 B.space B.hyperplane ((Order.height (genericPoint Y)).toNat + n) (openChow j 8 z)
  rw [moment_open A.space D (sq A.space j w u),e,C.moments base b dim u D (sq A.space j w u)]

include base b dim w u in
theorem chern (comm : e ≫ₘ d = j ≫ₘ i) (n : ℕ) (z : CH P 8) :
    openChow j 8 (chernT A na n z) = chernT B nb n (openChow j 8 z) := by
  obtain ⟨H⟩ := image_exists base A B comm
  exact Todd.virtual_natural (openChow j 8) (fun _ => 0) (segreT A na)
    (fun _ => 0) (segreT B nb) (fun _ _ => map_zero _)
    (H.segre base b dim w u na nb) n z

#print axioms Image.segre
#print axioms chern

end H4.Stacks433.EulerGeometry.Spread
end
