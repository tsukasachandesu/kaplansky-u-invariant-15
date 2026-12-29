import H4EulerGroundFiber
import H4Work10CoordinatesInitial

/-!
# 初期の二射に沿う実際の商束と部分束

初期模型と一般ファイバーは同じ超平面のモーメントを持つ。
第一の射の全射性を使い、分裂先への第二の射でも全ての類について作用を比較する。
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.Work.T05 H4.Work.T06 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Two.Ground
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

local instance : AlgebraicGeometry.IsNoetherian Gr.ground := Diagonal.noeth Gr.groundMap
local instance : IsIntegral Gr.ground := integral_ground
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
open H4.Work.T10 H4.Work.T05.OnFiber
open H4.LM.BaseChange
attribute [local instance] noethStage stageIntegral rootsChar
local notation "ι₀" => RingHom.id K₀

variable {F : Type} [Field F] (f : K₀ →+* F)

theorem model_ground_square :
    IsPullback (Family.forget f) (Family.proj f) Gr.groundMap (toBase f) :=
  (IsPullback.of_hasPullback (toBase f) Gr.groundMap).flip

abbrev toModel (m : ℤ) : CH Gr.ground m →+ CH (model f) m :=
  onChow (Family.forget f) m (principal_of_field (model_ground_square f) m)

theorem toModel_unit (m : ℤ) :
    toModel f m (prime m (genericPoint Gr.ground)) = prime m (genericPoint (model f)) :=
  field_unit (model_ground_square f) m

theorem toModel_quotient (i : ℕ) (x : CH Gr.ground 0) :
    toModel f 0 (quotient i x) = Q f i (toModel f 0 x) := by
  have := charZero_stage f
  rw [quotient,A4.segre_act _ _ (Fiber.relative_dim _ _ charts),quotient_moments]
  exact Stacks433.Moments.field_moments (model_ground_square f) space (bundle f) (square f)
    line 0 (5+i) x

theorem toModel_initial (m : ℤ) (x : CH Gr.ground m) :
    toModel ι₀ m x = (chowIso initialIso m).symm x := by
  obtain ⟨z,rfl⟩ := cl_surj m x
  exact (chowIso_cl initialIso.symm m z).symm

theorem initial_composite (m : ℤ) (x : CH Gr.ground m) :
    Initial.h m (toModel ι₀ m x) = toFiber m x := by
  have : Flat (Initial.diagonal.hom ≫ₘ modelMap ι₀ Symmetric.embed rfl) :=
    MorphismProperty.of_isPullback Initial.h_pullback.flip (Gr.fpqc_field Symmetric.embed).1.2
  have : Flat (Family.forget ι₀) := inferInstanceAs (Flat initialIso.hom)
  obtain ⟨z,rfl⟩ := cl_surj m x
  change Initial.h m (cl m (pullCycle (Family.forget ι₀) z)) = _
  rw [Initial.h_cl,pull_comp,Category.assoc,map_forget]
  rfl

theorem h_onto (m : ℤ) : Function.Surjective (Initial.h m) := by
  intro x
  obtain ⟨y,rfl⟩ := toFiber_onto m x
  exact ⟨_,initial_composite m y⟩

theorem h_quotient (i : ℕ) (x : CH (model ι₀) 0) :
    Initial.h 0 (Q ι₀ i x) = B.TwoGeneration.Q i (Initial.h 0 x) := by
  obtain ⟨z,rfl⟩ := (chowIso initialIso 0).symm.surjective x
  rw [← toModel_initial,← toModel_quotient,initial_composite,initial_composite,toFiber_quotient]

theorem s_quotient (i : ℕ) (x : CH Gr.fiber 0) :
    Initial.s 0 (B.TwoGeneration.Q i x) =
      splitQ Initial.toGeneric i (Initial.s 0 x) := by
  obtain ⟨y,rfl⟩ := h_onto 0 x
  rw [← h_quotient,Initial.square,Initial.square,restriction_quotient,split_quotient]

#print axioms toModel_quotient
#print axioms initial_composite
#print axioms h_onto
#print axioms h_quotient
#print axioms s_quotient

theorem h_sub (i : ℕ) (x : CH (model ι₀) 0) :
    Initial.h 0 (U ι₀ i x) = rankSix Six.sub i (Initial.h 0 x) := by
  rw [sub_read,Universal.fiber_sub]
  exact read_natural _ _ _ h_quotient i x

theorem s_sub (i : ℕ) (x : CH Gr.fiber 0) :
    Initial.s 0 (rankSix Six.sub i x) = splitU Initial.toGeneric i (Initial.s 0 x) := by
  rw [Universal.fiber_sub,splitU,sub_read]
  exact read_natural _ (splitQ Initial.toGeneric) _ s_quotient i x

theorem h_unit (m : ℤ) :
    Initial.h m (prime m (genericPoint (model ι₀))) = prime m (genericPoint Gr.fiber) := by
  rw [← toModel_unit ι₀,initial_composite,toFiber_unit]

theorem s_unit (m : ℤ) :
    Initial.s m (prime m (genericPoint Gr.fiber)) = prime m (genericPoint Initial.target) := by
  rw [← h_unit,Initial.square]
  exact (congrArg (splitRes ι₀ Symmetric.embed m)
    (field_unit (split_square ι₀) m)).trans
    (field_unit (lift_square ι₀ Symmetric.embed).choose_spec.choose_spec.2.1 m)

theorem h_eight : Initial.h 8 = mod8 (Initial.h 0) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := reduce_surjective 8 x
  obtain ⟨z,rfl⟩ := cl_surj 0 y
  rw [mod8_reduce,Initial.h_cl]
  exact Initial.h_cl 8 z

theorem s_eight : Initial.s 8 = mod8 (Initial.s 0) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := reduce_surjective 8 x
  obtain ⟨z,rfl⟩ := cl_surj 0 y
  rw [mod8_reduce,Initial.s_cl]
  exact Initial.s_cl 8 z

#print axioms h_sub
#print axioms s_sub
#print axioms h_unit
#print axioms s_unit
#print axioms h_eight
#print axioms s_eight

end H4.Stacks433.Two.Ground
end
