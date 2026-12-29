import H4Work05SpanFlat
import H4Work05SpanDegree

/-! # 各段の整数係数の超平面切断と固有順像の比較 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.LM H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

local infixr:80 " ≫ₘ " => CategoryTheory.CategoryStruct.comp
attribute [local instance] noethP
open H4.Work.T04 (flatCH flat_prime)
open H4.Work.T05.Degree (degree_lift)
open H4.Generic.Cycles (residueDegree)
variable {i : I} {a : Level i.val} (z : StageOver a)
  (r : closure z ⟶ closure (i:=0) firstStage)
  (sq : IsPullback r (projective z) (projective (i:=0) firstStage) z.down)
  (e : r ≫ₘ homogeneous (i:=0) firstStage = homogeneous z)

include sq e in
theorem whole_image (hi : i.val < 6) (y : z.Y) :
    r (whole z hi y) = whole (i:=0) firstStage (by decide) (z.down y) := by
  have := (rankTotal z hi).integral
  have := (rankTotal (i:=0) firstStage (by decide)).integral
  obtain ⟨u,hu,hv⟩ := vector_square z
  have h : affine z ≫ₘ r = u ≫ₘ affine (i:=0) firstStage := by
    apply (cancel_mono (embed (i:=0) firstStage).imageι).mp
    apply pullback.hom_ext
    · change _ ≫ₘ Box.base (field 0 firstStage) = _ ≫ₘ Box.base (field 0 firstStage)
      rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc]
      change affine z ≫ₘ r ≫ₘ projective (i:=0) firstStage =
        u ≫ₘ affine (i:=0) firstStage ≫ₘ projective (i:=0) firstStage
      rw [sq.w,← Category.assoc,over_stage,over_stage,hu.w]
    · change _ ≫ₘ second (i:=0) firstStage = _ ≫ₘ second (i:=0) firstStage
      rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc]
      change affine z ≫ₘ r ≫ₘ homogeneous (i:=0) firstStage =
        u ≫ₘ affine (i:=0) firstStage ≫ₘ homogeneous (i:=0) firstStage
      rw [e,homogeneous,homogeneous,← Category.assoc,affine,Scheme.Hom.toImage_imageι,
        ← Category.assoc (affine (i:=0) firstStage),affine,Scheme.Hom.toImage_imageι]
      change embed z ≫ₘ second z = u ≫ₘ embed (i:=0) firstStage ≫ₘ second (i:=0) firstStage
      rw [embed_snd,embed_snd,← Category.assoc,point_eq z u hu hv]
  rw [whole,whole,← Scheme.Hom.comp_apply,h,Scheme.Hom.comp_apply,(degree_lift hu.flip y).1]
  rfl

variable [GeometricallyIntegral z.down] [GeometricallyIntegral r] [Flat r]
    [LocallyOfFinitePresentation r]

include sq e in
/-- 射影束の平坦性を仮定しない。一般化をアフィン開に戻して最大性を使う。 -/
theorem whole_change (hi : i.val < 6) (x : P) :
    liftPoint r (whole (i:=0) firstStage (by decide) x) =
      whole z hi (liftPoint z.down x) := by
  have := (rankTotal z hi).integral
  let w := whole (i:=0) firstStage (by decide) x
  have h : whole z hi (liftPoint z.down x) ≤ liftPoint r w := by
    apply (le_lift r _ _).mpr
    rw [whole_image z r sq e,H4.Generic.Cycles.Flag.projection]
  refine (Specializes.antisymm h ?_).eq
  obtain ⟨v,hv⟩ := generalization_mem (affine z)
    (x:=liftPoint (q i z) (liftPoint z.down x)) (z:=liftPoint r w) h
  have eq : q i z v = liftPoint z.down x := by
    rw [← over_stage,Scheme.Hom.comp_apply,hv,(degree_lift sq w).1,whole_over]
  change liftPoint r w ≤ affine z (liftPoint (q i z) (liftPoint z.down x))
  rw [← hv]
  exact Specializes.map ((le_lift (q i z) v _).mpr eq.le) (affine z).continuous

theorem rho_prime (x : P) : z.ρ (prime 0 x) = prime 0 (liftPoint z.down x) := by
  obtain ⟨y,hy,top,ey⟩ := z.pulls x
  have h : y = liftPoint z.down x :=
    (Specializes.antisymm ((le_lift _ _ _).mpr hy.le)
      (top _ (H4.Generic.Cycles.Flag.projection _ _).le)).eq.symm
  rw [ey,h]

omit [GeometricallyIntegral z.down] in
theorem push_prime (a : Projective.NormAt z) (x : closure z) :
    Projective.down z a (prime 0 x) = (H4.Generic.Cycles.residueDegree (projective z) x : ℤ) •
      prime 0 (projective z x) := properPush_single _ _ _ _

include sq in
theorem push_change (a : Projective.NormAt z) (b : Projective.NormAt (i:=0) firstStage)
    (v : CH (closure (i:=0) firstStage) 0) :
    z.ρ (Projective.down (i:=0) firstStage b v) =
      Projective.down z a (flatCH r 0 v) := by
  have h : z.ρ.comp (Projective.down (i:=0) firstStage b) =
      (Projective.down z a).comp (flatCH r 0) := by
    apply ext_prime
    intro y
    refine (congrArg z.ρ (push_prime (i:=0) firstStage b y)).trans ?_
    rw [AddMonoidHom.comp_apply,flat_prime,push_prime z,map_zsmul,rho_prime z,
      (degree_lift sq y).1,(degree_lift sq y).2]
  exact DFunLike.congr_fun h v

#print axioms whole_change
#print axioms push_change

omit [GeometricallyIntegral z.down] in
theorem segre_prime (hi : i.val < 6) (G : Projective.Geometry z hi) (n : ℕ) (x : z.Y) :
    G.data.S n (prime 0 x) = Projective.down z G.norm ((G.H ^ (6+n)) (prime 0 (whole z hi x))) := by
  change Projective.down z G.norm ((G.H ^ (6+n)) (Projective.liftWhole z hi G.lift (prime 0 x))) = _
  rw [Projective.liftWhole,descend_prime]

include sq e in
/-- 各次数の Segre 作用を素サイクル上で比較する。 -/
theorem segre_change (hi : i.val < 6)
    (G : Projective.Geometry z hi)
    (G₀ : Projective.Geometry (i:=0) firstStage (by decide))
    (Q : H4.LM.QuasiProjective (baseMapToField z))
    (Q₀ : H4.LM.QuasiProjective (baseMapToField (i:=0) firstStage))
    (h : G.H = hyperplane z Q) (h₀ : G₀.H = hyperplane (i:=0) firstStage Q₀)
    (n : ℕ) (x : P) :
    z.ρ (G₀.data.S n (prime 0 x)) = G.data.S n (z.ρ (prime 0 x)) := by
  refine (congrArg z.ρ (segre_prime (i:=0) firstStage (by decide) G₀ n x)).trans ?_
  rw [rho_prime z x,segre_prime z hi G n,h,h₀,push_change z r sq G.norm G₀.norm,
    hyperplane_pull z r e Q Q₀,flat_prime,whole_change z r sq e hi]

end H4.Work.T05.OnFiber.Compactification

namespace H4.Work.T05.OnFiber.Projective
open Compactification (projective closure qp_six projective_square stage_integral segre_change)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
local instance : AlgebraicGeometry.IsNoetherian P := Diagonal.noeth fieldMap

/-- from_hyperplane の与える幾何について、五段の比較に追加入力は要らない。 -/
theorem comparison_of_hyperplane
    (G : ∀ (i : I) (hi : i.val < 6), Geometry (i:=i) (stage i.val hi.le) hi)
    (h : ∀ i hi, (G i hi).H = sixHyperplane i hi) :
    Comparison (fun i hi => (G i hi).data) := by
  intro i hi _ n _ _ x
  let z := stage i.val hi.le
  obtain ⟨r,sq,e⟩ := projective_square (i:=i) z
  have : GeometricallyIntegral z.down := stage_integral _ _
  have : Flat r := MorphismProperty.of_isPullback sq.flip inferInstance
  have : LocallyOfFinitePresentation r := MorphismProperty.of_isPullback sq.flip inferInstance
  have : GeometricallyIntegral r := MorphismProperty.of_isPullback sq.flip inferInstance
  exact segre_change z r sq e hi (G i hi) (G 0 (by decide)) (qp_six i hi)
    (qp_six 0 (by decide)) (h i hi) (h 0 (by decide)) n x

#check @comparison_of_hyperplane
#print axioms comparison_of_hyperplane
end H4.Work.T05.OnFiber.Projective
end
