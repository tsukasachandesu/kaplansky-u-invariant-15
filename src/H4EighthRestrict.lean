import H4EighthGr

/-! # 普通の Gr から共通模型への制限を一つの射で計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.LM.BaseChange H4.LM.IAS
open H4.Work.T09.GrNumbers H4.Work.T10 H4.Work.T10.Family H4.Work.T17
namespace H4.CommonField.Eighth
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
local infixr:80 " ≫ₛ " => CategoryStruct.comp
attribute [local instance] H4.Work.T09.Direct.integral_model noethStage
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth (genericMap Gr.π)

abbrev forget := inclusion Gr.π ≫ₛ Gr.atlas.bundle

theorem forget_cl (z : H4.LM.Z Gr.scheme) :
    Gr.restrictCH (cl 0 z) = cl 0 (pullCycle forget z) := by
  change cl 0 (Low.onOpen (inclusion Gr.π) (pullCycle Gr.atlas.bundle z)) = _
  rw [forget, ← pull_comp]
  apply congrArg (cl 0)
  ext t
  rw [pull_pre]
  rfl

variable (τ : Symmetric.F →+* ℂ)

abbrev toGr : Target τ ⟶ Gr.scheme :=
  modelMap Initial.toGeneric τ rfl ≫ₛ Initial.diagonal.inv ≫ₛ forget

local instance flatModel : Flat (modelMap Initial.toGeneric τ rfl) :=
  MorphismProperty.of_isPullback (model_square Initial.toGeneric τ rfl).flip (Gr.fpqc_field τ).1.2

def specializeGr : G →+ CH (Target τ) 0 := (fromGeneric τ 0).comp Gr.restrictCH

theorem specialize_cl (z : H4.LM.Z Gr.scheme) :
    specializeGr τ (cl 0 z) = cl 0 (pullCycle (toGr τ) z) := by
  rw [specializeGr,AddMonoidHom.comp_apply,forget_cl]
  change baseRes Initial.toGeneric τ 0 (chowIso Initial.diagonal 0 (cl 0 (pullCycle forget z))) = _
  rw [chowIso_cl]
  change cl 0 (pullCycle (modelMap Initial.toGeneric τ rfl)
    (pullCycle Initial.diagonal.inv (pullCycle forget z))) = _
  rw [pull_comp Initial.diagonal.inv, pull_comp]
  rfl

theorem specialize_unit :
    specializeGr τ (prime 0 (genericPoint Gr.scheme)) = prime 0 (genericPoint (Target τ)) := by
  rw [show prime 0 (genericPoint Gr.scheme) = cl 0 (Finsupp.single _ 1) from rfl,specialize_cl]
  have ge : IsGenericPoint (genericPoint (Target τ)) (toGr τ ⁻¹' closure {genericPoint Gr.scheme}) := by
    rw [(genericPoint_spec Gr.scheme).def,Set.preimage_univ]
    exact genericPoint_spec _
  rw [pull_single,Flag.components_of_generic ge,one_zsmul]
  rfl

theorem specialize_degree (d : ℕ) {x : G} (hx : x ∈ degree Gr.scheme 0 d) :
    specializeGr τ x ∈ degree (Target τ) 0 d := by
  obtain ⟨z,hz,rfl⟩ := hx
  change specializeGr τ (cl 0 z) ∈ degree (Target τ) 0 d
  rw [specialize_cl]
  refine ⟨_,?_,rfl⟩
  intro t ht
  rw [pull_value] at ht
  split at ht
  · exact (coheight_generic (toGr τ) t (by assumption)).trans (hz _ ht)
  · exact (ht rfl).elim

theorem specialize_reduce (x : G) :
    fromGeneric τ 8 (toFiber x) = reduce 8 (specializeGr τ x) := by
  change fromGeneric τ 8 (reduce 8 (Gr.restrictCH x)) =
    reduce 8 (fromGeneric τ 0 (Gr.restrictCH x))
  obtain ⟨z,e⟩ := cl_surj 0 (Gr.restrictCH x)
  rw [← e]
  change baseRes Initial.toGeneric τ 8 (chowIso Initial.diagonal 8 (cl 8 z)) =
    reduce 8 (baseRes Initial.toGeneric τ 0 (chowIso Initial.diagonal 0 (cl 0 z)))
  rw [chowIso_cl,chowIso_cl]
  rfl

#print axioms specialize_cl
#print axioms specialize_unit
#print axioms specialize_degree
#print axioms specialize_reduce
end H4.CommonField.Eighth
end
