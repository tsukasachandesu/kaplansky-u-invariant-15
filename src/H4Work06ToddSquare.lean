import H4Segre
import H4LowCover

/-!
# 滑らかで幾何的整な固有射の引き戻し

W の相対射影空間への閉埋め込みを基底変換し、Segre 埋め込みを合成する。
これで W ×ₚ B を補正群の生成元の始域として使える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.LM H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (B W : Source p)

theorem square_qp : QuasiProjective (pullback.snd W.f B.f ≫ B.f ≫ p) := by
  obtain ⟨n,i,hi,eq⟩ := W.projective
  let s := projectiveMap k n
  obtain ⟨e,he⟩ : ∃ e, IsPullback e (pullback.fst (B.f ≫ p) s) (pullback.fst p s) B.f :=
    ⟨_,((IsPullback.of_hasPullback (B.f ≫ p) s).of_bot'
      (IsPullback.of_hasPullback p s)).flip⟩
  have sq := IsPullback.of_hasPullback W.f B.f
  obtain ⟨j,hj,h⟩ : ∃ j, IsPullback (pullback.fst W.f B.f) j i e ∧
      j ≫ pullback.fst (B.f ≫ p) s = pullback.snd W.f B.f := by
    have t : IsPullback (pullback.fst W.f B.f) (pullback.snd W.f B.f)
        (i ≫ pullback.fst p s) B.f := by rw [show _ = W.f from eq]; exact sq
    exact ⟨_,t.of_bot' he,he.lift_snd _ _ _⟩
  have : IsClosedImmersion j := MorphismProperty.of_isPullback hj hi
  obtain ⟨m,u,hu,eu⟩ := projectiveAmbient_of_qp _ B.qp n
  exact ⟨m,j ≫ u,inferInstance,by rw [Category.assoc,eu,← Category.assoc,h]⟩

def composite (A : Source (B.f ≫ p)) : Source p where
  Y := A.Y
  f := A.f ≫ B.f
  smooth := by rw [Category.assoc]; infer_instance
  compact := by rw [Category.assoc]; infer_instance
  qp := by rw [Category.assoc]; exact A.qp

variable [Smooth B.f] [GeometricallyIntegral B.f]

def square : Source (B.f ≫ p) where
  Y := pullback W.f B.f
  f := pullback.snd W.f B.f
  integral := by have := source_noetherian p W; infer_instance
  smooth := by rw [← Category.assoc,← pullback.condition,Category.assoc]; infer_instance
  qp := square_qp B W

abbrev totalSpace := composite B (square B W)

section
variable {X Y : Scheme.{0}} (q : X ⟶ Y) [Smooth q] [GeometricallyIntegral q]
    [AlgebraicGeometry.IsNoetherian X] [IsLocallyNoetherian Y]

def flatPull (m : ℤ) : CH Y m →+ CH X m :=
  Flag.pullCH q (Flag.conditions_of_geometricallyReduced q) m

theorem flatPull_prime (m : ℤ) (x : Y) :
    flatPull q m (prime m x) = prime m (Flag.liftPoint q x) := by
  change cl m (BaseChange.pullCycle q (Finsupp.single x 1)) = _
  rw [Flag.pull_eq]
  change cl m (Finsupp.mapDomain _ _) = _
  rw [Finsupp.mapDomain_single]
  rfl

theorem flatPull_top [IsIntegral X] [IsIntegral Y] (m : ℤ) :
    flatPull q m (prime m (genericPoint Y)) = prime m (genericPoint X) := by
  rw [flatPull_prime]
  apply congrArg (prime m)
  have ht : genericPoint X ≤ Flag.liftPoint q (genericPoint Y) :=
    (Flag.le_lift q _ _).mpr (genericPoint_specializes _)
  exact (Specializes.antisymm ht (genericPoint_specializes _)).eq
end

#print axioms square
#print axioms flatPull_top
end H4.Work.T06
end
