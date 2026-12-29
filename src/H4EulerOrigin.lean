import H4EulerTwist
import H4EulerSixAtlas

/-!
# 六平面の零切断と整数係数の Chern 作用

通常の Grassmann 多様体、一般ファイバー、六段の旗の全てで
同じ零切断を使う。射影閉包に付け加えた一本の自明な直線により
逆 Segre 級数の第七成分は消える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.T06
open H4.Generic.Cycles.Diagonal
open H4.Work.FlagProbe
open H4.Generic H4.Generic.IncidenceChart H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Six.Local.Plane
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Work.T04.Hyperplane
variable {K : Type} [Field K] (z : Plane K)

/-- 普遍部分束の零ベクトルから得られる切断。 -/
theorem has_origin : ∃ i : z.Y ⟶ z.X, (i ≫ₘ z.π) = 𝟙 _ := by
  have h : Contains z.ground 0 := (sections z.ground).zero_mem
  obtain ⟨v,⟨hv,_⟩,_⟩ := Taut.represents z.ground 0 h
  have e : (𝟙 z.Y ≫ₘ z.ground) = v ≫ₘ Taut.bundle := by rw [hv,Category.id_comp]
  exact ⟨_,z.square.lift_fst (𝟙 _) v e⟩

abbrev origin := (has_origin z).choose ≫ₘ z.affine

theorem projection_origin : z.origin ≫ₘ z.projective = 𝟙 z.Y := by
  rw [origin,Category.assoc,affine,projective,← Category.assoc z.embed.toImage,
    Scheme.Hom.toImage_imageι,embed_fst]
  exact (has_origin z).choose_spec

theorem origin_closed : IsClosedImmersion z.origin := by
  have : IsSeparated z.projective := by unfold projective; infer_instance
  exact section_closed z.projective z.origin z.projection_origin

theorem origin_unit (x : z.Y) : IsUnit ((sectionAt z.homogeneous 0).eqn (z.origin x)) := by
  apply (nonvanishing _ _ _).mpr
  have eq : (z.affine ≫ₘ z.homogeneous) = z.pointAt ≫ₘ Box.ι K := by
    rw [affine,homogeneous,← Category.assoc,Scheme.Hom.toImage_imageι,embed_snd]
  let t := (has_origin z).choose x
  exact ⟨z.pointAt t,congrArg (fun f : z.X ⟶ projectiveSpace K 15 => f t) eq.symm⟩

variable [CharZero K] [AlgebraicGeometry.IsNoetherian z.Y] [Smooth z.field]
    [IsIntegral z.Y] (q : QuasiProjective (z.projective ≫ₘ z.field))

def source : Source z.field :=
  have := z.charts.smooth
  have := z.charts.integral
  have : IsProper z.projective := z.charts.property _ (properProjectiveMap K 6)
  { Y := z.closure
    f := z.projective
    integral := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian z.projective
    qp := q }

instance : Smooth (z.source q).f := z.charts.smooth
instance : GeometricallyIntegral (z.source q).f := z.charts.integral

abbrev hyper := Work.T04.asLine z.O1

theorem origin_zero (m : ℤ) (x : z.Y) :
    c₁ (z.source q) m z.hyper (prime m (z.origin x)) = 0 := by
  have := source_noetherian _ (z.source q)
  have : AlgebraicGeometry.IsNoetherian z.closure := this
  have := z.origin_closed
  let a := sectionAt z.homogeneous 0
  let D := a.data (z.origin x) (z.origin_unit x)
  have hc : D.cycle = 0 := by
    ext y
    rw [Finsupp.zero_apply]
    by_cases e : y ⋖ z.origin x
    · rw [D.atPoint e]
      obtain ⟨t,rfl⟩ := closed_specializations z.origin e.1.le
      have one : Ideal.span {D.eqn (z.origin t)} = ⊤ :=
        Ideal.span_singleton_eq_top.mpr (z.origin_unit t)
      unfold colength
      rw [one]
      simp
    exact D.away e
  rw [c₁,hyper,Work.T04.first_asLine,Work.T04.first_prime,
    ← z.O1.firstPrime_eq m a (z.origin_unit x),CutData.classOf]
  exact (congrArg (cl m) hc).trans (map_zero _)

#print axioms projection_origin
#print axioms origin_zero

theorem kill (m : ℤ) (x : CH z.Y m) :
    letI := z.origin_closed
    c₁ (z.source q) m z.hyper (closedPush z.origin m x) = 0 := by
  have := z.origin_closed
  have eq : (c₁ (z.source q) m z.hyper).comp (closedPush z.origin m) = 0 := by
    apply ext_prime
    intro t
    have a : closedPush z.origin m (prime m t) = prime m (z.origin t) := closedPush_single _ _ _ _
    exact (congrArg (c₁ (z.source q) m z.hyper) a).trans (z.origin_zero q m t)
  exact DFunLike.congr_fun eq x

variable [QuasiCompact z.field]

abbrev tautological := classes (z.source q) z.hyper 6
abbrev moments := A4.segreSeries (z.source q) z.hyper 6

theorem origin_class (m : ℤ) (x : CH z.Y m) :
    letI := z.origin_closed
    ∑ i ∈ Finset.range 7, (c₁ (z.source q) m z.hyper ^ (6-i))
      (pullB (z.source q) m (A3.act z.field m (z.tautological q) i x)) = closedPush z.origin m x := by
  have := z.origin_closed
  let B := z.source q
  have := source_noetherian _ B
  have c : Fiber.Charts z.field B.f (frames z.hyper) 6 := z.charts
  rw [tautological,classes_act _ _ c]
  exact Projective.section_class (pullB B m) (c₁ B m z.hyper) (sendAt m B)
    (fun i => momAt m B z.hyper (6+i)) (c.projection B.qp m) (fun _ _ => rfl)
    (fun _ _ h => Projective.ext B z.hyper c m h) x (closedPush z.origin m x)
    (section_down B m z.origin z.projection_origin x) (z.kill q m x)

theorem rank_bound (m : ℤ) {n : ℕ} (hn : 6 < n) :
    coeffs (z.source q) z.hyper m 6 n = 0 := by
  have := z.origin_closed
  let B := z.source q
  have := source_noetherian _ B
  have c : Fiber.Charts z.field B.f (frames z.hyper) 6 := z.charts
  exact section_rank (pullB B m) (c₁ B m z.hyper) (sendAt m B)
    (fun i => momAt m B z.hyper (6+i)) (c.projection B.qp m) (fun _ _ => rfl)
    (fun _ _ h => Projective.ext B z.hyper c m h) (closedPush z.origin m)
    (section_down B m z.origin z.projection_origin) (z.kill q m) hn

theorem rank {n : ℕ} (hn : 6 < n) (d : ℤ) : z.tautological q d n = 0 := by
  have h : A3.act z.field 0 (z.tautological q) n = A3.act z.field 0 0 n := by
    rw [tautological,classes_act _ _ z.charts,z.rank_bound q 0 hn,
      A3.act_vanish _ _ 0 _ (fun _ => rfl)]
  exact series_ext h d

theorem six : A3.six z.field (z.tautological q) = z.tautological q := by
  funext d n
  unfold A3.six
  split
  · subst n
    exact (classes_zero (z.source q) z.hyper z.charts d).symm
  split
  · rfl
  · exact (z.rank q (by omega) d).symm

theorem inverse :
    Stacks.Chow.gradedRightInv (A3.six z.field (z.tautological q)) = z.moments q := by
  rw [z.six q]
  exact classes_inverse (z.source q) z.hyper z.charts

theorem quotient :
    quotientChern (A3.act z.field 0 (z.tautological q)) = A3.act z.field 0 (z.moments q) := by
  funext i
  rw [← A3.quotient, z.inverse q]

#print axioms origin_class
#print axioms rank
#print axioms six
#print axioms inverse
#print axioms quotient

theorem moment_classes (m : ℤ) :
    A3.act z.field m (z.tautological q) =
      EulerGeometry.Projective.chern (A3.act z.field m (z.moments q)) := by
  rw [tautological,moments,classes_act (z.source q) z.hyper z.charts,
    segre (z.source q) z.hyper z.charts]

theorem read_six :
    A3.act z.field 0 (z.tautological q) = rankSix (Moments.chern (A3.act z.field 0 (z.moments q))) := by
  let a := A3.act z.field 0 (z.moments q)
  have az : a 0 = 1 := by
    unfold a moments
    rw [segre (z.source q) z.hyper z.charts]
    exact DFunLike.ext _ _ (normalized_at 0 (z.source q) z.hyper z.charts.fibers).2
  funext n
  by_cases h : 6 < n
  · rw [A3.act_vanish _ _ _ _ (z.rank q h),rankSix,if_neg (by omega),if_neg (by omega)]
  rw [z.moment_classes q,rankSix]
  split
  · subst n
    exact chern_zero a az
  rw [if_pos (by omega)]
  exact (chern_head a az (by omega)).symm

theorem quotient_from_plane :
    quotientChern (Moments.chern (A3.act z.field 0 (z.moments q))) =
      A3.act z.field 0 (z.moments q) := by
  have h : rankSix (A3.act z.field 0 (z.tautological q)) = A3.act z.field 0 (z.tautological q) := by
    rw [z.read_six q]
    funext n
    simp only [rankSix]
    split_ifs <;> rfl
  have eq := z.quotient q
  unfold quotientChern totalSix at eq ⊢
  rw [h,z.read_six q] at eq
  exact eq

#print axioms moment_classes
#print axioms read_six
#print axioms quotient_from_plane

end Six.Local.Plane
end H4.Stacks433.Two
end
