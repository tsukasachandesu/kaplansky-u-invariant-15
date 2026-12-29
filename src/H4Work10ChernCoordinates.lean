import H4Work10ChernBundle
import H4Work10CoordinatesInitial

/-! # 共通の射影束から分裂模型の通常の Chern 作用と座標を移す
体の間での高次 Chern 作用の交換、単位保存、制限の正方形は結論になる。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM
open H4.LM.Truncated H4.Work.T06
namespace H4.Work.T10.Family
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
attribute [local instance] noethStage

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (σ : F →+* E)

local instance stageIntegral : IsIntegral (model f) := by
  have : GeometricallyIntegral (proj f) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (toBase f) Gr.groundMap).flip
      Gr.geometric_ground
  exact GeometricallyIntegral.isIntegral_of_subsingleton (proj f)

abbrev splitProj := proj ((inclusion f).comp f)
abbrev toGround := forget ((inclusion f).comp f)

theorem splitRes_unit (m : ℤ) :
    splitRes f σ m (prime m (genericPoint (splitModel f))) =
      prime m (genericPoint (splitModel (σ.comp f))) := by
  have := charZero_stage ((inclusion f).comp f)
  exact field_unit (lift_square f σ).choose_spec.choose_spec.2.1 m

theorem across_ground : across f σ ≫ₛ toGround f = toGround (σ.comp f) := by
  have h := (lift_square f σ).choose_spec.choose_spec.2.2
  change across f σ ≫ₛ splitMap f = splitMap (σ.comp f) ≫ₛ modelMap f σ rfl at h
  have w := congrArg (fun j => j ≫ₛ forget f) h
  rw [Category.assoc,Category.assoc,map_forget] at w
  unfold splitMap at w
  rw [map_forget,map_forget] at w
  exact w

variable {Z : Scheme.{0}} {π : Z ⟶ Gr.ground}
    (A : Source (splitProj f)) (B : Source (splitProj (σ.comp f)))
    {a : A.Y ⟶ Z} {b : B.Y ⟶ Z}
    (pa : IsPullback a A.f π (toGround f))
    (pb : IsPullback b B.f π (toGround (σ.comp f)))

include pa pb in
theorem across_bundle :
    ∃ u : B.Y ⟶ A.Y, u ≫ₛ a = b ∧ IsPullback u B.f A.f (across f σ) := by
  let u := pa.lift b (B.f ≫ₛ across f σ) (by rw [Category.assoc,across_ground,pb.w])
  have ha : u ≫ₛ a = b := pa.lift_fst _ _ _
  refine ⟨u,ha,IsPullback.of_right ?_ (pa.lift_snd _ _ _) pa⟩
  rw [ha,across_ground]
  exact pb

local instance rootsChar : CharZero (fieldOfRoots f) := charZero_stage ((inclusion f).comp f)

variable [Smooth A.f] [Smooth B.f] [GeometricallyIntegral A.f] [GeometricallyIntegral B.f]
    (h : Line Z) {U : Op (splitModel f)} {V : Op (splitModel (σ.comp f))}
    (src : EulerSix A (h.pull a) U) (tgt : EulerSix B (h.pull b) V)
    (desc : DivisorCriterion B.f) (chart : ChartFive B)
    (flags : ∀ x, FiberFlag B (h.pull b) 5 (Flag.liftPoint B.f x))

include pa pb src tgt desc chart flags

/-- 直線は共通の射影束から引き戻す。両体の間の射と直線の比較も構成する。 -/
theorem splitRes_chern (i : ℕ) (x : CH (splitModel f) 0) :
    splitRes f σ 0 (quotientChern U i x) = quotientChern V i (splitRes f σ 0 x) := by
  obtain ⟨u,hu,sq⟩ := across_bundle f σ A B pa pb
  have rel := relation B (h.pull b) desc V chart flags tgt
  rw [← hu,Line.pull_comp] at rel
  exact field_chern (lift_square f σ).choose_spec.choose_spec.2.1 A B sq (h.pull a) src rel i x

variable (D : ∀ {L : Type} [Field L] (g : K₀ →+* L), IntegralBasis (splitModel g))
    (hb : normalized (D f) (quotientChern U) (prime 0 (genericPoint (splitModel f))))
    (hd : normalized (D (σ.comp f)) (quotientChern V)
      (prime 0 (genericPoint (splitModel (σ.comp f)))))

include hb hd

theorem splitRes_columns (i : H4.Initial.Label) :
    splitRes f σ 0 (D f i) = D (σ.comp f) i :=
  integral_transport _ _ hb hd _ (splitRes_unit f σ 0)
    (splitRes_chern f σ A B pa pb h src tgt desc chart flags) i

/-- 全ての三成分に対する比較。余次元 2 への所属は不要。 -/
theorem after_field (x : Carrier (model f)) :
    T09.after (ordinary (D (σ.comp f))) (restriction (σ.comp f) 8)
      (restrictAll (baseRes f σ 8) x) =
      T09.after (ordinary (D f)) (restriction f 8) x := by
  apply T09.compare _ _ _ _ _ (splitRes f σ 8) _ (field_square f σ 8)
  intro i
  rw [splitRes8,ordinary_apply,mod8_reduce,ordinary_apply,
    splitRes_columns f σ A B pa pb h src tgt desc chart flags @D hb hd]

#print axioms splitRes_unit
#print axioms splitRes_chern
#print axioms after_field
end H4.Work.T10.Family
end
