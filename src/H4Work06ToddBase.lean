import H4Work06ToddSquare
import H4Work05SpanDegree
import H4SeedBundle
import H4Work06ToddTransfer

/-! # 基底変換とファイバーの開チャートからの次元計算 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open H4.LM (source_noetherian)
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {W : Source p} {l : Line W.Y} {ds : Pieces p W}

open H4.LM H4.LM.Truncated H4.LM.Corrected
open _root_.Kaplansky.Twist

open CategoryTheory.Limits
open H4.Generic (eta flatStalk)
set_option backward.isDefEq.respectTransparency.types false
variable (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]

section
variable {U X V Y : Scheme.{0}} {r : U ⟶ X} {g : U ⟶ V} {q : X ⟶ Y} {d : V ⟶ Y}
    [AlgebraicGeometry.IsNoetherian U] [AlgebraicGeometry.IsNoetherian V]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [Smooth r] [Smooth d] [GeometricallyIntegral r] [GeometricallyIntegral d]
    [IsProper g] [IsProper q]

theorem base_change (sq : IsPullback r g q d) (hq : DivisorCriterion q)
    (hg : DivisorCriterion g) (m : ℤ) (v : CH X m) :
    flatPull d m (properPush q hq m v) = properPush g hg m (flatPull r m v) := by
  suffices (flatPull d m).comp (properPush q hq m) =
      (properPush g hg m).comp (flatPull r m) from DFunLike.congr_fun this v
  apply ext_prime
  intro x
  obtain ⟨e,h⟩ := T05.Degree.degree_lift sq x
  have hq' : properPush q hq m (prime m x) =
      (residueDegree q x : ℤ) • prime m (q x) := properPush_single _ _ _ _
  have hg' (u : U) : properPush g hg m (prime m u) =
      (residueDegree g u : ℤ) • prime m (g u) := properPush_single _ _ _ _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,flatPull_prime,hg',
    hq',map_zsmul,flatPull_prime,e,h]

end

variable (W : Source p)

/-- 任意の体上のファイバーに五次元の標準アフィン開集合を一つ取れること。 -/
def ChartFive : Prop :=
  ∀ (K : Type) [Field K] (x : Spec (.of K) ⟶ P),
    ∃ j : Spec (.of (MvPolynomial (Fin 5) K)) ⟶ pullback x B.f, IsOpenImmersion j

theorem affine_five (K : Type) [Field K] :
    (Order.height (genericPoint (Spec (.of (MvPolynomial (Fin 5) K))))).toNat = 5 := by
  let A := CommRingCat.of (MvPolynomial (Fin 5) K)
  have e : (Order.height (⊤ : Spec A) : WithBot ℕ∞) = ((5 : ℕ∞) : WithBot ℕ∞) := by
    rw [Order.height_top_eq_krullDim,Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum A),
      Order.krullDim_orderDual]
    change ringKrullDim (MvPolynomial (Fin 5) K) = _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]
    simp
  change (Order.height (⊤ : Spec A)).toNat = 5
  rw [WithBot.coe_injective e]
  rfl

theorem total_dim (chart : ChartFive B) : (totalSpace B W).dim = W.dim + 5 := by
  let a := eta W.Y
  have : Flat a := flatStalk _ _
  obtain ⟨j,hj⟩ := chart W.Y.functionField (a ≫ W.f)
  have sq := IsPullback.of_hasPullback (a ≫ W.f) B.f
  obtain ⟨i,hi⟩ : ∃ i, IsPullback (pullback.fst (a ≫ W.f) B.f) i a (pullback.fst W.f B.f) :=
    ⟨_,sq.of_bot' (IsPullback.of_hasPullback _ _)⟩
  have : Flat i := MorphismProperty.of_isPullback hi inferInstance
  have : IsPreimmersion i := MorphismProperty.of_isPullback hi inferInstance
  have := source_noetherian p W
  unfold Source.dim
  rw [← affine_five W.Y.functionField]
  refine generic_dimension (W.f ≫ p) (pullback.fst W.f B.f ≫ W.f ≫ p)
    (j ≫ pullback.fst (a ≫ W.f) B.f) (j ≫ i) ?_
  simp only [Category.assoc,← hi.w_assoc]
  rfl

def pullB [IsLocallyNoetherian P] (m : ℤ) : CH P m →+ CH B.Y m :=
  letI := source_noetherian p B
  flatPull B.f m

def pullW (m : ℤ) : CH W.Y m →+ CH (totalSpace B W).Y m :=
  letI := source_noetherian p W
  letI : AlgebraicGeometry.IsNoetherian (pullback W.f B.f) := source_noetherian p (totalSpace B W)
  flatPull (pullback.fst W.f B.f) m

theorem pullW_top (m : ℤ) : pullW B W m (prime m (genericPoint W.Y)) =
    prime m (genericPoint (totalSpace B W).Y) := by
  have := source_noetherian p W
  have : AlgebraicGeometry.IsNoetherian (pullback W.f B.f) := source_noetherian p (totalSpace B W)
  exact flatPull_top (pullback.fst W.f B.f) m

theorem pullB_send [IsLocallyNoetherian P] (D : ChernData p)
    (a : DivisorCriterion (square B W).f) (z : Carrier W.Y) :
    lift (pullB B 8) (send D W z) =
      lift (properPush (square B W).f a 8) (lift (pullW B W 8) z) := by
  have := source_noetherian p B
  have := source_noetherian p W
  have : AlgebraicGeometry.IsNoetherian (pullback W.f B.f) := source_noetherian p (totalSpace B W)
  have e := base_change (IsPullback.of_hasPullback W.f B.f) (D.descend W) a 8
  exact Prod.ext (e _) (Prod.ext (e _) (e _))

#print axioms base_change
#print axioms total_dim
#print axioms pullB_send
end H4.Work.T06
end
