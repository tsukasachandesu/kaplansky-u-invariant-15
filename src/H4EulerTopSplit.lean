import H4EulerTopChange
import H4Work10CoordinatesInitial

/-! # 選んだ有限分裂体の間で全ての行が保たれる -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.TopNumbers
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

attribute [local instance] noethStage stageIntegral rootsChar
open PointCut H4.Stacks433.Two.Ground.Split
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.Work.T09 H4.Work.T09.Direct
open H4.Work.T05.Weight H4.Generic.Cycles.Diagonal H4.LM.Truncated
open H4.LM.BaseChange H4.CommonField H4.FlagTests
attribute [local instance] IndexDegree.model_proper
variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (σ : F →+* E)

variable {a : K₀ →+* E} {p : model a ⟶ model f}

/-- 体の上の正方形に加えて、最初の模型への射を保つことが必要。 -/
theorem dual_over (e : σ.comp f = a)
    (b : p ≫ₘ Family.proj f = Family.proj a ≫ₘ Spec.map (CommRingCat.ofHom σ))
    (t : p ≫ₘ Family.forget f = Family.forget a) (d : OnPrincipal p 0)
    (h : divisible f) (k : divisible a) (i : Fin 20) (x : CH (model f) 0) :
    dual a k i (onChow p 0 d x) = dual f h i x := by
  have hp : p = modelMap f σ e :=
    pullback.hom_ext (b.trans (map_proj f σ e).symm) (t.trans (map_forget f σ e).symm)
  subst p
  subst a
  exact dual_base f σ h k i x

theorem split_dual (i : Fin 20) (x : CH (splitModel f) 0) :
    (splitTests (σ.comp f)).D i (splitRes f σ 0 x) = (splitTests f).D i x := by
  let j := (lift_square f σ).choose
  have q := (lift_square f σ).choose_spec.choose_spec
  have e : j.comp ((Family.inclusion f).comp f) =
      (Family.inclusion (σ.comp f)).comp (σ.comp f) := congrArg (fun u => RingHom.comp u f) q.1
  have t : across f σ ≫ₘ Family.forget ((Family.inclusion f).comp f) =
      Family.forget ((Family.inclusion (σ.comp f)).comp (σ.comp f)) := by
    have eq : across f σ ≫ₘ splitMap f = splitMap (σ.comp f) ≫ₘ modelMap f σ rfl := q.2.2
    have z := congrArg (fun r => r ≫ₘ Family.forget f) eq
    unfold splitMap at z
    rw [Category.assoc,Category.assoc,map_forget,map_forget,map_forget] at z
    exact z
  exact dual_over _ j e q.2.1.w t (across_field f σ 0)
    (split_even f) (split_even (σ.comp f)) i x

theorem split_read (i : Fin 20) (x : CH (splitModel f) 8) :
    Direct.read (splitTests (σ.comp f)) i (splitRes f σ 8 x) =
      Direct.read (splitTests f) i x := by
  rw [Direct.read,Direct.read,splitTests,splitTests,extract_dual,extract_dual,splitRes8]
  exact modEight_map _ _ _ _ (mod8_reduce _) (AddMonoidHom.ext (split_dual f σ i)) x

theorem split_natural (i : Fin 20) (x : CH (model f) 8) :
    Direct.read (splitTests (σ.comp f)) i (restriction (σ.comp f) 8 (baseRes f σ 8 x)) =
      Direct.read (splitTests f) i (restriction f 8 x) := by
  rw [field_square,split_read]

theorem initial_degrees (i : Fin 20) (x : CH (splitModel (RingHom.id K₀)) 0) :
    (splitTests Initial.toGeneric).D i (Initial.lift x) =
      (splitTests (RingHom.id K₀)).D i x :=
  split_dual (RingHom.id K₀) Symmetric.embed i x

#print axioms split_dual
#print axioms split_read
#print axioms split_natural
#print axioms initial_degrees


theorem restriction_base (m : ℤ) :
    restriction f m = baseRes f (Family.inclusion f) m := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := cl_surj m x
  rfl

theorem split_after (x : Carrier (model f)) :
    Direct.after (splitTests (σ.comp f)) (restriction (σ.comp f) 8)
      (restrictAll (baseRes f σ 8) x) = Direct.after (splitTests f) (restriction f 8) x := by
  change row (Direct.read _ 0 (restriction _ 8 (baseRes f σ 8 x.1)))
    (Direct.read _ 1 (restriction _ 8 (baseRes f σ 8 x.1)))
    (Direct.read _ 2 (restriction _ 8 (baseRes f σ 8 x.2.1)))
    (Direct.read _ 8 (restriction _ 8 (baseRes f σ 8 x.2.2))) = _
  rw [split_natural,split_natural,split_natural,split_natural]
  rfl

theorem read_closed [IsAlgClosed E] (i : Fin 20) (x : CH (model f) 8) :
    Direct.read (closedTests (σ.comp f)) i (baseRes f σ 8 x) =
      Direct.read (splitTests f) i (restriction f 8 x) := by
  let := σ.toAlgebra
  let j : fieldOfRoots f →ₐ[F] E := IsAlgClosed.lift
  have e : j.toRingHom.comp (Family.inclusion f) = σ :=
    RingHom.ext fun a => j.commutes a
  have eq := read_base _ j.toRingHom (split_even f) (split_laws f)
    (closed_even _) (closed_laws _) i (restriction f 8 x)
  rw [restriction_base,baseRes_comp] at eq
  change Direct.read (closedTests ((j.toRingHom.comp (Family.inclusion f)).comp f)) i
    (baseRes f (j.toRingHom.comp (Family.inclusion f)) 8 x) = _ at eq
  rw [e] at eq
  exact eq

theorem after_closed [IsAlgClosed E] (x : Carrier (model f)) :
    Direct.after (closedTests (σ.comp f)) (baseRes f σ 8) x =
      Direct.after (splitTests f) (restriction f 8) x := by
  change row (Direct.read _ 0 (baseRes f σ 8 x.1)) (Direct.read _ 1 (baseRes f σ 8 x.1))
    (Direct.read _ 2 (baseRes f σ 8 x.2.1)) (Direct.read _ 8 (baseRes f σ 8 x.2.2)) = _
  rw [read_closed,read_closed,read_closed,read_closed]
  rfl

#print axioms split_after
#print axioms read_closed
#print axioms after_closed

end H4.Stacks433.Two.Ground.TopNumbers
end
