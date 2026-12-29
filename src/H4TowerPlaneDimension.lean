import H4EulerTopChange
import H4EulerComparison
import H4EulerPointNumber
import H4LowDegrees
import H4Work17EndpointModel
import H4Work10SourceDimension

/-! # 点を切り出す六つの商束作用から模型の次元を読む -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Generic.Cycles.Low
open H4.LM H4.LM.BaseChange H4.Work.T06 H4.Work.T09 H4.Work.T10 H4.Work.T10.Family
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.PointCut
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
attribute [local instance] noethStage stageIntegral rootsChar IndexDegree.model_proper
variable {F : Type} [Field F] (f : K₀ →+* F)

/-- 六つの作用の重みは 33。分裂後の次数 64 が非零なのでこれが模型の次元。 -/
theorem model_dimension : (Order.height (genericPoint (model f))).toNat = 33 := by
  have := charZero_stage f
  let g := Family.inclusion f
  let a := prime 0 (genericPoint (model f))
  have unit : baseRes f g 0 a = prime 0 (genericPoint (model (g.comp f))) :=
    field_unit (model_square f g rfl) 0
  have d : degreeOn f (six f a) = 64 := by
    rw [← TopNumbers.degree_base f g]
    change degreeOn (g.comp f) (baseRes f g 0 (Q f 8 (Q f 7 (Q f 6 (Q f 5 (Q f 4 (Q f 3 a))))))) = _
    simp only [base_quotient,unit]
    exact split_degree f
  have h : a ∈ degree (model f) 0 0 := by
    refine ⟨_,single_hom ?_,rfl⟩
    rw [Nat.cast_zero,Order.coheight_eq_zero]
    exact fun _ _ => genericPoint_specializes _
  have step (i : ℕ) {n : ℕ} {x : CH (model f) 0} (hx : x ∈ degree (model f) 0 n) :
      Q f i x ∈ degree (model f) 0 (n+i) := by
    rw [quotient_action]
    exact Two.Universal.act_degree _ _ _ _ hx
  have z : six f a ∈ degree (model f) 0 33 :=
    step 8 (step 7 (step 6 (step 5 (step 4 (step 3 h)))))
  obtain ⟨w,hw,e⟩ := z
  by_contra bad
  have hz : degreeOn f (QuotientAddGroup.mk w) = 0 := by
    rw [degreeOn,cycleDegree_sum]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases pos : 0 < residueDegree (proj f) x
    · have ht := (Low.codim_iff (proj f) x 33).mpr (hw x (Finsupp.mem_support_iff.mp hx))
      rw [Corrected.pointCodim,closed_height_zero x ((residueDegree_pos_iff_closed _ _).mp pos),
        ENat.toNat_zero]
        at ht
      omega
    rw [Nat.eq_zero_of_not_pos pos,Nat.cast_zero,zero_mul]
  rw [e,d] at hz
  contradiction

theorem source_three (W : Source (proj f)) (h : Corrected.codim W = 30) : W.dim = 3 := by
  rw [Corrected.codim,model_dimension] at h
  omega

#check model_dimension
#print axioms model_dimension
#print axioms source_three
end H4.Stacks433.Plane
end
