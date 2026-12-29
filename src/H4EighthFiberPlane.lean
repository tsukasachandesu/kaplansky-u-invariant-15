import H4EighthInfinity
import H4EighthPlane

/-! # 無限遠の射影空間から六点の条件を導く
座標旗の生成・五回の切断・終点の次数を同じ射影空間上で証明する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.LM (projectiveSpace projectiveMap)
open H4.Work.T04.Hyperplane H4.Work.FlagProbe
open Compactification (projective)
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)
  {D : Scheme.{0}} [IsIntegral D] (r : D ⟶ z.Y) [IsClosedImmersion r]

abbrev fiberBase := pullback.fst (H4.Generic.eta D ≫ r) (p z)

/-- 一般点の埋め込みと閉埋め込みはいずれも剰余体を変えない。 -/
theorem degree_over_generic (y : H4.Generic.Cycles.fiber r (p z)) :
    residueDegree (projective z) (atGeneric z r y) = residueDegree (fiberBase z r) y := by
  let j := pullback.snd (H4.Generic.eta D ≫ r) (p z)
  have e : (j ≫ₘ edge z) ≫ₘ projective z = fiberBase z r ≫ₘ (H4.Generic.eta D ≫ₘ r) := by
    rw [Category.assoc]
    exact pullback.condition.symm
  have eq := congrArg (fun f => residueDegree f y) e
  rw [residueDegree_comp (j ≫ edge z) (projective z),
    residueDegree_comp (fiberBase z r) (H4.Generic.eta D ≫ r),residueDegree_one (j ≫ edge z),
    residueDegree_one (H4.Generic.eta D ≫ r),one_mul,mul_one] at eq
  have snd : (incl r (p z) ≫ₘ jD z r) = j := by
    open H4.Generic in
      simp [j,jD,H4.Generic.Cycles.incl,slice,pullback.map]
  rw [← snd] at eq
  exact eq

open Compactification (whole X0)

/-- 最初の切断について測るのは無限遠の一般点での余長だけである。 -/
def SimpleAt (y : H4.Generic.Cycles.fiber r (p z)) : Prop :=
  ∀ h : atGeneric z r y ≤ whole z hi (r (genericPoint D)),
    colength h ((X0 z).eqn (atGeneric z r y)) = 1

variable [Flat (projective z)] [LocallyOfFinitePresentation (projective z)]
  [GeometricallyIntegral (projective z)]

theorem first_at_top (y : H4.Generic.Cycles.fiber r (p z))
    (top : ∀ u, u ≤ y) (simple : SimpleAt z hi r y) :
    restrict r (p z) (firstCycle z hi r) = Finsupp.single y 1 := by
  let t := atGeneric z r y
  let s := whole z hi (r (genericPoint D))
  have lt : t < s := by
    have le : t ≤ s := by
      unfold s
      rw [whole_lift]
      exact (le_lift _ _ _).mpr (atGeneric_over z r y).le
    refine ⟨le,fun back => ?_⟩
    have eq : t = s := (Specializes.antisymm le back).eq.symm
    have out := (Compactification.outside_iff z t).mpr ⟨_,rfl⟩
    rw [eq] at out
    exact out ⟨_,rfl⟩
  have adj : t ⋖ s := by
    apply cover_of_colength lt (a:=(X0 z).eqn t)
    · rw [IsLocalRing.mem_maximalIdeal]
      intro unit
      have len := simple lt.le
      change colength lt.le ((X0 z).eqn t) = 1 at len
      simp [colength,Ideal.span_singleton_eq_top.mpr unit] at len
    · rw [simple lt.le]; decide
  ext u
  rw [firstCycle_at,H4.Work.T04.Surface.coefficient]
  by_cases e : u = y
  · subst u
    rw [dif_pos adj,simple adj.1.le,Finsupp.single_eq_same]
    rfl
  · have lt' : atGeneric z r u < t := by
      have a := (top u).map (incl r (p z)).continuous
      have b := a.map (jD z r).continuous
      have le : atGeneric z r u ≤ t := b.map (edge z).continuous
      refine ⟨le,fun back => ?_⟩
      have eq : atGeneric z r u = t := (Specializes.antisymm le back).eq.symm
      exact e ((incl r (p z)).isEmbedding.injective
        ((jD z r).isEmbedding.injective ((edge z).isEmbedding.injective eq)))
    rw [dif_neg (fun h => h.2 lt' lt),Finsupp.single_eq_of_ne e]

/-- 一般ファイバーの射影座標、超平面束の枠の変換と X₀ の重複度。 -/
def FiberPlane : Prop :=
  ∃ e : projectiveSpace D.functionField 5 ≅ H4.Generic.Cycles.fiber r (p z),
    e.hom ≫ₘ fiberBase z r = projectiveMap D.functionField 5 ∧
    Nonempty (Frames.FrameChange ((fiberLine z r).pull e.hom)
      (bundle (𝟙 (projectiveSpace D.functionField 5)))) ∧
    SimpleAt z hi r (e.hom (Plane.eta D.functionField 5))

theorem steps_of_plane (plane : FiberPlane z hi r) : FiberSteps z hi r := by
  obtain ⟨e,hb,⟨hl⟩,h0⟩ := plane
  have : Infinite D.functionField :=
    Infinite.of_injective _ (Spec.preimage (H4.Generic.eta D ≫ r ≫ Compactification.field i z)).hom.injective
  let y : Fin 6 → H4.Generic.Cycles.fiber r (p z) :=
    fun j => e.hom (Plane.face D.functionField 5 j.val)
  have top : ∀ u, u ≤ e.hom (Plane.eta D.functionField 5) := by
    intro u
    obtain ⟨v,rfl⟩ := e.hom.surjective u
    exact (genericPoint_specializes v).map e.hom.continuous
  refine ⟨y,Plane.face_cells D.functionField 5 e.hom _ ?_,?_,?_,?_⟩
  · intro j hj
    exact ⟨⟨j,by omega⟩,rfl⟩
  · rw [first_at_top z hi r _ top h0]
    rfl
  · intro j
    exact Plane.map_cut D.functionField e.hom (fiberLine z r) hl j.val j.isLt
  · rw [degree_over_generic]
    have eq := residueDegree_comp e.hom (fiberBase z r) (Plane.face D.functionField 5 5)
    rw [hb,Plane.face_degree _ _ _ le_rfl,if_pos rfl,residueDegree_one e.hom,mul_one] at eq
    exact eq.symm

#print axioms degree_over_generic
#print axioms first_at_top
#print axioms steps_of_plane
end H4.Work.T05.OnFiber.Projective
end
