import H4Eq10Origin
import H4Eq10Path
import H4Eq10Prescribed

/-! # 延長と二つの体変更を同じ模型上で行う -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.LM H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
open Kap15 Kap15.Hilbert H4.Generic.IncidenceChart H4.Work.T10 H4.Work.T10.Family
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
variable {E : Type} [Field E]
attribute [local instance] noethStage stageIntegral
open H4.Generic.Cycles.ResidueHeight H4.Work.T04.Hyperplane LM.Corrected
variable {K : Type} [Field K] (f : K₀ →+* k) (e : k →+* E) (g : E →+* K)

theorem codim_change (A : Source (proj f)) (B : Source (proj (e.comp f)))
    (h : B.dim = A.dim) : codim B = codim A := by
  have ht := component_height (model_square f e rfl) (genericPoint _) ⟨trivial,fun w _ z =>
    (Specializes.antisymm z (genericPoint_specializes w)).eq⟩
  unfold codim
  rw [h,ht]

theorem prepare {ds dt : List ℕ} (hg : ChartPath E K g ds) (hp : ChartPath k K (g.comp e) dt)
    (b : Spec (.of E) ⟶ projectiveSpace k 15) [Flat b.toImage] [IsPreimmersion b.toImage]
    (hb : b ≫ₘ projectiveMap k 15 = Spec.map (CommRingCat.ofHom e))
    (v : Fin 16 → E) (hv : Same (std b) (constant (𝟙 _) v))
    (s : Fin 16 → k) (hq : On (b.imageι ≫ₘ projectiveMap k 15) s (std b.imageι))
    (hd : (tr (Spec.map (CommRingCat.ofHom e))).toNat = 14)
    (A : Source (proj (e.comp f))) :
    let h := proj ((g.comp e).comp f)
    ∃ (W : Source (proj f)) (Y B : Source h) (j : Y.Y ⟶ W.Y) (a : B.Y ⟶ A.Y)
      (L : Line W.Y) (c : Family Y.Y 15) (i : B.Y ⟶ Y.Y),
      IsPullback j Y.f W.f (modelMap f (g.comp e) rfl) ∧
      IsPullback a B.f A.f (modelMap (e.comp f) g rfl) ∧
      codim W = codim A - 14 ∧ codim Y = codim W ∧ Y.dim = B.dim + 14 ∧
      (∀ l, (L.pull j).IsSection (c l)) ∧ Spans c ∧
      On (Y.f ≫ₘ h) (fun l => g (e (s l))) c ∧
      Mono i ∧ i ≫ₘ Y.f = B.f ∧ PointFiber (Y.f ≫ₘ h) c (fun l => g (v l)) i := by
  obtain ⟨W,r,u,hr,hu,pb,eqn,dim⟩ := origin f e b hb s hq A
  rw [hd] at dim
  obtain ⟨Y,j,hy,dy⟩ := base_source f hp W
  obtain ⟨B,a,ha,da⟩ := base_source (e.comp f) hg A
  obtain ⟨i,hi,fi,pt⟩ := prescribed f e g b hb v hv W A r u hr hu pb Y B j a hy ha
  refine ⟨W,Y,B,j,a,Work.T04.asLine (bundle r),Homogeneous.read j (std r),i,hy,ha,?_,
    codim_change f _ W Y dy,by omega,fun l => section_read (std_regular r l) j,
    (std_spans r).base j,?_,hi,fi,pt⟩
  · have ht := component_height (model_square f e rfl) (genericPoint _) ⟨trivial,fun w _ z =>
      (Specializes.antisymm z (genericPoint_specializes w)).eq⟩
    unfold codim
    rw [ht]
    omega
  · have z := eqn.read j
    rw [(hy.paste_vert (model_square f (g.comp e) rfl)).w] at z
    intro t
    simpa only [κ_spec,RingHom.comp_apply] using z t

#print axioms prepare
end H4.Stacks433.Eq10
end
