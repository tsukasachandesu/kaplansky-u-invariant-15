import H4EulerGround

/-!
# 初期体の任意の拡大と分裂体における Euler 式

一つの射影空間束を引き戻す。D3 用の分裂体ではそのまま splitBundle となり、
商束の Chern 作用は同じ体上での超平面のモーメントで計算できる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.Work.T05 H4.Work.T06 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
open H4.Work.T10
namespace H4.Stacks433.Two.Ground
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

local instance : AlgebraicGeometry.IsNoetherian Gr.ground := Diagonal.noeth Gr.groundMap
local instance : IsIntegral Gr.ground := integral_ground
attribute [local instance] noethStage stageIntegral rootsChar

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (σ : F →+* E)

/-- 任意の拡大体上に底を替えた射影束。 -/
def bundle : Source (Family.proj f) where
  Y := pullback space.f (Family.forget f)
  f := pullback.snd _ _
  integral := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian
    (pullback.snd space.f (Family.forget f))
  qp := qp_field ((IsPullback.of_hasPullback space.f (Family.forget f)).paste_vert
    (IsPullback.of_hasPullback (toBase f) Gr.groundMap).flip) space.qp

instance : Smooth (bundle f).f :=
  inferInstanceAs (Smooth (pullback.snd space.f (Family.forget f)))
instance : GeometricallyIntegral (bundle f).f :=
  inferInstanceAs (GeometricallyIntegral (pullback.snd space.f (Family.forget f)))

abbrev top : (bundle f).Y ⟶ space.Y := pullback.fst space.f (Family.forget f)
abbrev hyperplane := line.pull (top f)

theorem square : IsPullback (top f) (bundle f).f space.f (Family.forget f) :=
  IsPullback.of_hasPullback _ _

theorem atlas : Fiber.Charts (Family.proj f) (bundle f).f (frames (hyperplane f)) 5 :=
  charts.pull_fields _ (square f)

abbrev tautological : A3.Series (Family.proj f) :=
  letI := charZero_stage f
  classes (bundle f) (hyperplane f) 5

abbrev U : Op (model f) := A3.act (Family.proj f) 0 (tautological f)
abbrev Q : Op (model f) := quotientChern (U f)

theorem euler :
    letI := charZero_stage f
    EulerSix (bundle f) (hyperplane f) (U f) := by
  have := charZero_stage f
  exact graded_euler_six _ _ (atlas f)

theorem euler_first :
    letI := charZero_stage f
    B.EulerFirst (bundle f) (hyperplane f) 5 (B.residue 2 (by decide)
      (fundamental (chernData (Cotangent.models (Family.proj f))) (bundle f)).2.1) := by
  have := charZero_stage f
  exact B.source_first_all _ _ (atlas f) _

theorem quotient_action :
    letI := charZero_stage f
    Q f = A3.act (Family.proj f) 0 (A4.segreSeries (bundle f) (hyperplane f) 5) := by
  have := charZero_stage f
  exact graded_quotient _ _ (atlas f)

theorem quotient_moments (i : ℕ) :
    letI := charZero_stage f
    Q f i = A4.moments (bundle f) (hyperplane f) 0 (5+i) := by
  have := charZero_stage f
  rw [quotient_action,A4.segre_act _ _ (Fiber.relative_dim _ _ (atlas f))]

def field_operators :
    letI := charZero_stage f
    Operators (B.canonical (Family.proj f)) (Q f) := by
  have := charZero_stage f
  rw [quotient_action]
  exact projective_operators _ _ (atlas f)

#print axioms atlas
#print axioms euler
#print axioms euler_first
#print axioms quotient_moments
#print axioms field_operators

/-- D3 の分裂模型でも同じ射影束を使う。 -/
abbrev splitU := U ((Family.inclusion f).comp f)
abbrev splitQ := Q ((Family.inclusion f).comp f)

theorem split_atlas :
    Fiber.Charts (splitProj f) (splitBundle f space).f
      (frames (line.pull (splitBundleMap f space))) 5 :=
  atlas ((Family.inclusion f).comp f)

theorem split_euler :
    EulerSix (splitBundle f space) (line.pull (splitBundleMap f space)) (splitU f) :=
  euler ((Family.inclusion f).comp f)

theorem split_first :
    B.EulerFirst (splitBundle f space) (line.pull (splitBundleMap f space)) 5
      (B.residue 2 (by decide)
        (fundamental (chernData (Cotangent.models (splitProj f))) (splitBundle f space)).2.1) :=
  euler_first ((Family.inclusion f).comp f)

theorem split_moments : Stacks433.Moments.Q f space line = splitQ f :=
  Stacks433.Moments.Q_eq f space line charts (split_euler f)

theorem split_quotient (i : ℕ) (x : CH (splitModel f) 0) :
    splitRes f σ 0 (splitQ f i x) = splitQ (σ.comp f) i (splitRes f σ 0 x) := by
  rw [← split_moments,← split_moments]
  exact Stacks433.Moments.splitRes_Q f σ space line i x

#print axioms split_atlas
#print axioms split_euler
#print axioms split_first
#print axioms split_moments
#print axioms split_quotient

theorem bundle_square :
    ∃ u : (bundle (σ.comp f)).Y ⟶ (bundle f).Y, u ≫ₘ top f = top (σ.comp f) ∧
      IsPullback u (bundle (σ.comp f)).f (bundle f).f (modelMap f σ rfl) := by
  let b := (bundle (σ.comp f)).f ≫ₘ modelMap f σ rfl
  have e : top (σ.comp f) ≫ₘ space.f = b ≫ₘ Family.forget f := by
    unfold b
    rw [Category.assoc,map_forget]
    exact (square _).w
  let u := (square f).lift _ _ e
  have h : u ≫ₘ top f = top (σ.comp f) := (square f).lift_fst ..
  refine ⟨u,h,IsPullback.of_right ?_ ((square f).lift_snd _ _ _) (square f)⟩
  rw [h,map_forget]
  exact square _

theorem field_moments (m : ℤ) (i : ℕ) (x : CH (model f) m) :
    letI := charZero_stage f
    letI := charZero_stage (σ.comp f)
    baseRes f σ m (momAt m (bundle f) (hyperplane f) i x) =
      momAt m (bundle (σ.comp f)) (hyperplane (σ.comp f)) i (baseRes f σ m x) := by
  have := charZero_stage f
  have := charZero_stage (σ.comp f)
  obtain ⟨u,hu,sq⟩ := bundle_square f σ
  have h := Stacks433.Moments.field_moments (model_square f σ rfl)
    (bundle f) (bundle (σ.comp f)) sq (hyperplane f) m i x
  have hv : (hyperplane f).pull u = hyperplane (σ.comp f) := by
    change (line.pull (top f)).pull u = line.pull (top (σ.comp f))
    rw [← hu,Line.pull_comp]
  rw [hv,A4.moments,A4.moments,A3.hyper_eq,A3.hyper_eq] at h
  exact h

theorem base_quotient (i : ℕ) (x : CH (model f) 0) :
    baseRes f σ 0 (Q f i x) = Q (σ.comp f) i (baseRes f σ 0 x) := by
  have := charZero_stage f
  have := charZero_stage (σ.comp f)
  rw [quotient_action,quotient_action,segre _ _ (atlas f),segre _ _ (atlas (σ.comp f))]
  exact field_moments f σ 0 _ x

theorem restriction_quotient (i : ℕ) (x : CH (model f) 0) :
    restriction f 0 (Q f i x) = splitQ f i (restriction f 0 x) :=
  base_quotient f (Family.inclusion f) i x

#print axioms bundle_square
#print axioms field_moments
#print axioms base_quotient
#print axioms restriction_quotient

theorem sub_read : U f = rankSix (LM.Moments.chern (Q f)) := by
  have := charZero_stage f
  have e : U f = coeffs (bundle f) (hyperplane f) 0 5 := classes_act _ _ (atlas f) 0
  have h : U f = EulerGeometry.Projective.chern
      (R:=AddMonoid.End (CH (model f) 0)) (Q f) := by
    rw [e,quotient_action,segre _ _ (atlas f)]
  have z : Q f 0 = AddMonoidHom.id _ := quotient_zero (U f)
  have r : rankSix (U f) = U f := by rw [e,rank_six _ _ (atlas f)]
  rw [← r]
  funext n
  simp only [rankSix]
  split
  · rfl
  split
  · rw [h]
    exact (chern_head (R:=AddMonoid.End (CH (model f) 0)) (Q f) z (by omega)).symm
  rfl

theorem read_natural {X Y : Scheme.{0}} (a : Op X) (b : Op Y)
    (r : CH X 0 →+ CH Y 0) (h : ∀ i x, r (a i x) = b i (r x)) (n : ℕ) (x : CH X 0) :
    r (rankSix (LM.Moments.chern a) n x) = rankSix (LM.Moments.chern b) n (r x) := by
  simp only [rankSix]
  split
  · rfl
  split
  · exact LM.Moments.chern_natural r a b h n x
  exact map_zero r

theorem base_sub (i : ℕ) (x : CH (model f) 0) :
    baseRes f σ 0 (U f i x) = U (σ.comp f) i (baseRes f σ 0 x) := by
  rw [sub_read,sub_read]
  exact read_natural _ _ _ (base_quotient f σ) i x

theorem restriction_sub (i : ℕ) (x : CH (model f) 0) :
    restriction f 0 (U f i x) = splitU f i (restriction f 0 x) :=
  base_sub f (Family.inclusion f) i x

theorem split_sub (i : ℕ) (x : CH (splitModel f) 0) :
    splitRes f σ 0 (splitU f i x) = splitU (σ.comp f) i (splitRes f σ 0 x) := by
  rw [splitU,splitU,sub_read,sub_read]
  exact read_natural (splitQ f) (splitQ (σ.comp f)) _ (split_quotient f σ) i x

#print axioms sub_read
#print axioms base_sub
#print axioms restriction_sub
#print axioms split_sub

end H4.Stacks433.Two.Ground
end
