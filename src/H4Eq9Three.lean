import H4Eq8PencilDegree
import H4BIntrinsic
import H4BModTwo
import H4BModelPairs
import H4TowerPlaneAbsolute
import H4FlagPlaneCut
import H4HironakaIAS

/-! # 式 (9)　三次元の源の接束の三次 Newton 和は偶数

担当：Claude（`H4Eq9Split.md`）。監査書 §5。

源を体 `K` の点の上の源と読み直し、式 (8) の次数公式を次数 `-3` で使う。
点の上では相対次元が正なので重複度が零になり、第一補正の法 2 が消える。
第一補正は源の絶対接束だけで決まるので、接束の次数が偶数になる。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06 H4.Work.T09 H4.Work.T10
open H4.Work.T10.Family H4.Work.T17
open H4.Stacks433 H4.Stacks433.A3 H4.Stacks433.EulerGeometry H4.Stacks433.Plane
open H4.Stacks433.Two.Ground.PointCut H4.Stacks433.Cotangent
namespace H4.Stacks433.Eq9Three
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
attribute [local instance] noethStage stageIntegral rootsChar IndexDegree.model_proper

section Point
variable {K : Type} [Field K] [CharZero K]

/-- 体の点は準射影的。 -/
theorem point_qp : QuasiProjective (𝟙 (Spec (CommRingCat.of K))) := by
  obtain ⟨j, hj, _⟩ := H4.Work.FlagProbe.Plane.rational K 0
  have := properProjectiveMap K 0
  have := isClosedImmersion_of_comp_eq_id (projectiveMap K 0) j hj
  exact ⟨0, j, inferInstance, hj⟩

theorem point_height : Order.height (genericPoint (Spec (CommRingCat.of K))) = 0 := by
  have : Subsingleton (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact Order.height_eq_zero.mpr fun b _ => le_of_eq (Subsingleton.elim _ _)

theorem image_height (x : Spec (CommRingCat.of K)) : Order.height x = 0 := by
  have : Subsingleton (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact Order.height_eq_zero.mpr fun b _ => le_of_eq (Subsingleton.elim _ _)
end Point

/-- 二つの構造射が等しければ、接束の作用は射影化の選び方によらない。 -/
theorem tangent_same {k : Type} [Field k] [CharZero k] {Y : Scheme.{0}} [IsIntegral Y]
    [IsNoetherian Y] {s s' : Y ⟶ Spec (.of k)} [Smooth s] [Smooth s'] (e : s = s')
    (A : Projectivization s s (𝟙 Y)) (B : Projectivization s' s' (𝟙 Y)) :
    A3.act s 0 (A4.tangent A) = A3.act s' 0 (A4.tangent B) := by
  subst e
  have h : segAt 0 A = segAt 0 B := by
    obtain ⟨c⟩ := comparison_over A B (𝟙 Y) (Category.id_comp _).symm
    funext j
    exact (comparison_same 0 c _).symm
  rw [tangent_action, tangent_action, h]

variable {K : Type} [Field K] (h : K₀ →+* K) (W : Source (proj h))

/-- 源を体の点の上の源と読み直す。 -/
def pointSource : Source (𝟙 (Spec (CommRingCat.of K))) where
  Y := W.Y
  f := W.f ≫ₘ proj h
  integral := W.integral
  smooth := by rw [Category.comp_id]; exact W.smooth
  proper := by
    have := IndexDegree.model_proper h
    infer_instance
  compact := by rw [Category.comp_id]; exact W.compact
  qp := by rw [Category.comp_id]; exact W.qp

/-- 監査書 §5。模型上の三次元の源では、絶対接束の三次 Newton 和の次数は偶数。 -/
theorem three_even (hd : W.dim = 3) :
    (2 : ℤ) ∣ degreeOn h (sendAt 0 W (absoluteS3 h W)) := by
  have := charZero_stage h
  have := IndexDegree.model_proper h
  have := source_noetherian (proj h) W
  let p : Spec (CommRingCat.of K) ⟶ Spec (.of K) := 𝟙 _
  let V : Source p := pointSource h W
  let r : Resolution p := IAS.resolution p point_qp
  let M := Cotangent.models p
  have vdim : V.dim = 3 := hd
  have gap : B.gap V = 3 := by
    rw [B.gap, vdim, image_height]
    rfl
  have codim : Corrected.codim V = -3 := by
    rw [Corrected.codim, vdim, point_height]
    rfl
  have zero : V.degree = 0 := B.degree_zero V (by omega)
  have formula := H4.LM.Corrected.Pencil.Deformation.pencil_degree (-3) r
  have first := (B.first_iff_mod_two M r (-3)).mp
    (B.first_of_degree (B.canonical p) r (-3) formula)
  have test := first V codim (by omega)
  rw [zero, zero_zsmul, B.intrinsic_of_drop M point_qp V (by omega)] at test
  have := source_noetherian p V
  have cap : ((B.intrinsicData M).terms V).1 =
      properPush V.f ((chernData M).descend V) 8
        (Todd.t (A3.act (V.f ≫ₘ p) 8 (A4.tangent (M V).1)) (prime 8 (genericPoint V.Y))) := by
    rw [A4.tangent_act (M V).1 (Cotangent.smooth_dimensions p M V).1
      ((projections V).source (M V).1.space)]
    rfl
  have move : Todd.t (A3.act (V.f ≫ₘ p) 8 (A4.tangent (M V).1)) (prime 8 (genericPoint V.Y)) =
      reduce 8 (Todd.t (A3.act (V.f ≫ₘ p) 0 (A4.tangent (M V).1)) (prime 0 (genericPoint V.Y))) := by
    exact ((Todd.commute (reduce 8) _ _ (fun i x => act_reduce (V.f ≫ₘ p) 8 _ i x)
      (prime 0 (genericPoint V.Y))).1).symm
  have same : Todd.t (A3.act (V.f ≫ₘ p) 0 (A4.tangent (M V).1)) (prime 0 (genericPoint W.Y)) =
      -absoluteS3 h W := by
    have e := tangent_same (s := V.f ≫ₘ p) (s' := W.f ≫ₘ proj h) (Category.comp_id _)
      (M V).1 (Cotangent.models (proj h) W).1
    rw [e]
    rfl
  rw [cap, move, properPush_reduce, B.residue_reduce] at test
  change reduce 2 (properPush V.f ((chernData M).descend V) 0
    (Todd.t (A3.act (V.f ≫ₘ p) 0 (A4.tangent (M V).1)) (prime 0 (genericPoint W.Y)))) = 0 at test
  rw [same] at test
  have even : (2 : ℤ) ∣ cycleDegree (W.f ≫ₘ proj h) ((chernData M).descend V)
      (-absoluteS3 h W) := by
    have k := (properPush_reduce_eq_zero_iff (W.f ≫ₘ proj h) ((chernData M).descend V) 2
      (-absoluteS3 h W)).mp
    refine k ?_
    rw [properPush_reduce]
    exact test
  rw [map_neg, dvd_neg] at even
  refine even.trans (dvd_of_eq ?_)
  change fieldSpecEquiv K (properPush (W.f ≫ₘ proj h) _ 0 (absoluteS3 h W)) =
    fieldSpecEquiv K (properPush (proj h) _ 0 (properPush W.f _ 0 (absoluteS3 h W)))
  rw [properPush_comp W.f (proj h) (Work.T03.descend (proj h) W)
    (Work.T03.criterion (𝟙 _) (proj h)) 0]
  rfl

#print axioms point_qp
#print axioms tangent_same
#print axioms three_even
end H4.Stacks433.Eq9Three
end
