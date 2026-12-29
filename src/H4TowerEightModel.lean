import H4TowerEightModelPoint

/-! # 最後の十変数の拡大後でも模型上の全閉点の次数は八の倍数
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag
open Kap15.H4Coordinates.Cuts
namespace H4.Tower.Eight
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E : Type} [Field F] [Field E] {A B : Type} [CommRing A] [CommRing B]

open Kap15 H4.Work.T09.IndexDegree
variable {X Y Z : Scheme.{0}} {P : Witness F}
open Topology TopologicalSpace
open Kap15.H4Coordinates Kap15.QuadricCycle.Chart
open H4.Generic H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.BaseChange
open Kap15.Index Kap15.Hilbert.OddSection
open H4.Generic.IncidenceChart Kap15.LowFlag
attribute [local instance] noethStage H4.Work.T09.Direct.integral_model model_proper
variable (f : K₀ →+* F)

variable {a : Fin 10 → F} [IsIntegral (projective a)]
  [GeometricallyIntegral (projectBase a)] [Flat (projectBase a)]
  [LocallyOfFinitePresentation (projectBase a)] [QuasiCompact (projectBase a)]
  {g : F →+* E} {b : fiber (projectBase a) (proj f) ⟶ Spec (.of E)}
  (sq : IsPullback (pullback.snd (eta (projective a) ≫ projectBase a) (proj f))
    b (proj f) (Spec.map (CommRingCat.ofHom g)))
  (ha : ∀ i, a i ≠ 0) (hd : IsSquare (-(∏ i, a i)))
  (s : SplitsThree (m:=8) (Kap15.coeff f) (tail a))
  (idx : IndexBound F 4 (EvenAlg (Kap15.coeff f)))
  (idx' : IndexBound E 3 (EvenAlg (g ∘ Kap15.coeff f)))

include sq ha hd s idx idx'

theorem fiber_eight (w : fiber (projectBase a) (proj f)) : 8 ∣ residueDegree b w := by
  have := charZero_stage f
  let := g.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let r := projectBase a
  have : IsProper b := MorphismProperty.of_isPullback sq inferInstance
  have := Diagonal.noeth b
  have := Diagonal.noeth (pullback.fst (proj f) r)
  let db := H4.Work.T03.criterion (𝟙 _) b
  let dv := H4.Work.T03.criterion (𝟙 _) (proj f)
  let N := (AddSubgroup.zmultiples (8:ℤ)).comap
    ((cycleDegree b db).comp (other (proj f) r 0))
  have all (t : total (proj f) r) : prime 0 t ∈ N := by
    refine product_generation (proj f) ha hd s (point_frame f) N ?_ ?_ ?_ t
    · intro x
      rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,Int.mem_zmultiples_iff,
        degree_full (proj f) r sq db dv x]
      exact model_degree f dv idx _
    · intro z hz
      rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,other_vertical _ _ _ _ hz,map_zero]
      exact AddSubgroup.zero_mem _
    · intro z hz
      rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,Int.mem_zmultiples_iff]
      exact degree_seven (proj f) r sq db (coeff_ne f) idx' z hz
  apply residue_all db _ w
  intro x
  have h := all (reverseMap (proj f) r x)
  rwa [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,Int.mem_zmultiples_iff,
    reverse_chow] at h

theorem model_eight (z : model (g.comp f)) : 8 ∣ residueDegree (proj (g.comp f)) z := by
  obtain ⟨e,he,_⟩ := model_iso (f:=f) (g:=g) sq
  obtain ⟨w,rfl⟩ := e.hom.surjective z
  have h := fiber_eight f sq ha hd s idx idx' w
  rwa [← he,Cycles.residueDegree_comp,Cycles.residueDegree_one e.hom,mul_one] at h

#print axioms fiber_eight
#print axioms model_eight
end H4.Tower.Eight
end
