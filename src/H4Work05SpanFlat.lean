import H4Work05SpanSquare
import H4FlagFlatChern
import H4FlagPlane
import H4Work05ChernFlags

/-! # 六段で列を忘れる射の幾何的整性と超平面作用 -/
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
local instance noethP : AlgebraicGeometry.IsNoetherian P := Diagonal.noeth fieldMap

section
variable {U E B S : Scheme.{0}} (j : U ⟶ E) (q : E ⟶ B) (p : B ⟶ S)
    [IsOpenImmersion j] [Flat q] [GeometricallyIntegral q] [LocallyOfFinitePresentation q]
    [LocallyOfFiniteType p] [QuasiCompact p] [hp : GeometricallyIntegral p]

/-- 各ファイバーで空でない束の開集合を、既に取った列の上で選ぶ。 -/
theorem open_step (onto : Surjective (j ≫ q)) : GeometricallyIntegral ((j ≫ q) ≫ p) := by
  constructor
  intro K _ g T f t pb
  let a := pullback.fst p g
  have : IsIntegral (pullback p g) :=
    hp.geometrically_isIntegral g _ _ (.of_hasPullback p g)
  have : AlgebraicGeometry.IsNoetherian (pullback p g) := Diagonal.noeth (pullback.snd p g)
  obtain ⟨r,hr⟩ : ∃ r : T ⟶ pullback p g, IsPullback f r (j ≫ q) a :=
    ⟨_,pb.of_bot' (IsPullback.of_hasPullback p g)⟩
  have : Surjective r := MorphismProperty.of_isPullback hr onto
  have : Nonempty T := ⟨((r.surjective (genericPoint _)).choose)⟩
  obtain ⟨w,hw⟩ : ∃ w : T ⟶ pullback q a, IsPullback f w j (pullback.fst q a) :=
    ⟨_,hr.of_bot' (IsPullback.of_hasPullback q a)⟩
  have : IsOpenImmersion w := MorphismProperty.of_isPullback hw inferInstance
  exact isIntegral_of_isOpenImmersion w
end

theorem stage_integral (n : ℕ) (hn : n ≤ 6) : GeometricallyIntegral (stage n hn).down := by
  induction n with
  | zero =>
    change GeometricallyIntegral (𝟙 P)
    constructor
    intro K _ g T f t pb
    have : IsIso t := pb.isIso_snd_of_isIso
    exact IsIntegral.of_isIso (inv t)
  | succ n ih =>
    let i : I := ⟨n,by omega⟩
    let z := stage n (by omega)
    have : GeometricallyIntegral z.down := ih _
    have := (rankTotal (i:=i) z hn).integral
    change GeometricallyIntegral ((j i z ≫ q i z) ≫ z.down)
    apply open_step
    constructor
    intro y
    obtain ⟨v,hv⟩ := in_open (i:=i) z hn y
    exact ⟨v, by rw [Scheme.Hom.comp_apply,hv,H4.Generic.Cycles.Flag.projection]⟩

variable {i : I} {a : Level i.val} (z : StageOver a)

theorem projective_fp : LocallyOfFinitePresentation (projective z) := by infer_instance

theorem projective_flat [Flat (projective (i:=0) firstStage)] : Flat (projective z) := by
  obtain ⟨r,hr,_⟩ := projective_square z
  exact MorphismProperty.of_isPullback hr inferInstance

theorem projective_integral [GeometricallyIntegral (projective (i:=0) firstStage)] :
    GeometricallyIntegral (projective z) := by
  obtain ⟨r,hr,_⟩ := projective_square z
  exact MorphismProperty.of_isPullback hr inferInstance

#print axioms stage_integral
#print axioms projective_flat
#print axioms projective_integral

section
open H4.Work.T04.Hyperplane
variable {X Y : Scheme.{0}} {k : Type} [Field k] {n : ℕ}
  (r : X ⟶ Y) (g : Y ⟶ projectiveSpace k n)

theorem coeff_pull {U : Y.Opens} {i : Fin (n+1)} (h : U ≤ H4.Work.T04.Hyperplane.patch g i) (l : Fin (n+1)) :
    r.app U (H4.Work.T04.Hyperplane.coeff g h l) = H4.Work.T04.Hyperplane.coeff (r ≫ g) (U:=r ⁻¹ᵁ U) (i:=i) (fun _ e => h e) l := by
  have p : r ⁻¹ᵁ U ≤ H4.Work.T04.Hyperplane.patch (r ≫ g) i := fun _ e => h e
  have e : (r ∣_ U) ≫ₘ H4.Work.T04.Hyperplane.lift g h = H4.Work.T04.Hyperplane.lift (r ≫ g) p := by
    apply (cancel_mono (Segre.chart k i)).mp
    rw [Category.assoc,lift_chart,lift_chart,← Category.assoc,morphismRestrict_ι,Category.assoc]
  rw [H4.Work.T04.Hyperplane.coeff,← CommRingCat.comp_apply,H4.Work.FlagProbe.Plane.restrict_top,
    CommRingCat.comp_apply,← Segre.coord_comp,e]
  rfl

theorem bundle_pull : (H4.Work.T04.Hyperplane.bundle g).pull r = H4.Work.T04.Hyperplane.bundle (r ≫ g) := by
  unfold H4.Generic.Cycles.Frames.pull H4.Work.T04.Hyperplane.bundle
  congr 1
  funext x y
  apply Units.ext
  exact coeff_pull r g (U:=chartAt g (r x) ⊓ chartAt g (r y))
    (i:=idx g (r x)) inf_le_left (idx g (r y))
end

open H4.Work.T04 (flatCH flat_power flat_prime)

/-- 同次座標の一致を使い、O(1) の任意回の作用を引き戻す。 -/
theorem hyperplane_pull (r : closure z ⟶ closure (i:=0) firstStage)
    [Flat r] [LocallyOfFinitePresentation r] [GeometricallyIntegral r]
    (e : r ≫ₘ homogeneous (i:=0) firstStage = homogeneous z)
    (q : H4.LM.QuasiProjective (baseMapToField z))
    (q₀ : H4.LM.QuasiProjective (baseMapToField (i:=0) firstStage))
    (n : ℕ) (v : CH (closure (i:=0) firstStage) 0) :
    flatCH r 0 ((hyperplane (i:=0) firstStage q₀ ^ n) v) =
      (hyperplane z q ^ n) (flatCH r 0 v) := by
  have he : (O1 (i:=0) firstStage).pull r = O1 z := by
    rw [O1,bundle_pull,e]
  have h := flat_power r (O1 (i:=0) firstStage) 0 q₀ q n v
  rw [he] at h
  exact h

#print axioms hyperplane_pull
end H4.Work.T05.OnFiber.Compactification
end
