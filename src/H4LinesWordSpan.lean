import H4LinesAgreement
import H4EulerPlaneWords

/-! # 余次元 2, 5, 8 の整数係数の商束の語の生成部分群で読み取りが一致する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Eighth.Quadric H4.LM
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
open H4.Generic.Cycles.Frame H4.Work.T09 H4.Work.T09.Direct H4.Work.T17
open H4.Stacks433.Two H4.Stacks433.Two.Euler H4.Stacks433.Two.Universal
open H4.Work.FlagProbe.Plane H4.LM.Truncated
attribute [local instance] integral_model model_noetherian
open H4.Work.T09.GrNumbers H4.Work.T09.Seed H4.Work.T05.Weight
open H4.Stacks433.Two.Ground.Split

open H4.Stacks433.EulerGeometry
variable (τ : Symmetric.F →+* ℂ)


local notation "T₀" => topTests τ

open H4.Stacks433.EulerGeometry.Lines
open H4.Stacks433.EulerGeometry.Lines.Rays
open H4.LM.Corrected
set_option maxRecDepth 4096

private def flagPart (d : ℕ) : (degree Gr.scheme 0 d) →+ Triple :=
  AddMonoidHom.mk' (fun x => readAt d (fun i => Direct.read T₀ i
    (reduce 8 (specializeGr τ x.val)))) (by
      intro x y
      have add (n : ℕ) (p q : ZMod 8) : (if d = n then p+q else 0) =
          (if d = n then p else 0) + (if d = n then q else 0) := by split <;> simp
      simp only [AddSubgroup.coe_add,readAt,map_add,add,Work.T09.row,Prod.mk_add_mk,Prod.mk.injEq,mul_add]
      exact ⟨trivial,by abel,by abel⟩)

private def chart (d : ℕ) (hd : d < 10) : (degree Gr.scheme 0 d) →+ Vieta.Poly :=
  AddMonoidHom.mk' (fun x => readPoly d x.val) (by
    intro x y
    apply Vieta.integral_ext
    intro v _
    have e : extendGr d (x+y).val = extendGr d x.val + extendGr d y.val := by
      rw [extendGr,extendGr,extendGr,dif_pos ⟨hd,(x+y).property⟩,dif_pos ⟨hd,x.property⟩,
        dif_pos ⟨hd,y.property⟩]
      let z : (degree Gr.scheme 0 d) →+ (degree (D six) 0 d) :=
        ((spanPull six 0).comp (degree Gr.scheme 0 d).subtype).codRestrict _
          (fun t => span_degree six t.property)
      exact congrArg Subtype.val (map_add ((comparison six 0 d hd).symm.toAddMonoidHom.comp z) x y)
    rw [map_add,read_eval,read_eval,read_eval,Rays.sample,Rays.sample,Rays.sample,e,map_add])

private def chartPart (d : ℕ) (hd : d < 10) : (degree Gr.scheme 0 d) →+ Triple :=
  AddMonoidHom.mk' (fun x => surveyAt d (coefficient8 (chart d hd x))) (by
    intro x y
    have add (n : ℕ) :
        (if d = n then coefficient8 (chart d hd (x+y)) else 0) =
        (if d = n then coefficient8 (chart d hd x) else 0) +
        (if d = n then coefficient8 (chart d hd y) else 0) := by
      split
      · funext i
        simp [coefficient8,map_add]
      · exact (zero_add _).symm
    simp only [surveyAt,add]
    simp [survey,Work.T09.row,mul_add,mul_sub]
    refine ⟨?_,?_,?_⟩ <;> abel)

theorem agreement_span {d : ℕ} (hd : d = 2 ∨ d = 5 ∨ d = 8) {x : G}
    (hx : x ∈ Frame.words Universal.U d) :
    readAt d (fun i => Direct.read T₀ i (reduce 8 (specializeGr τ x))) =
      surveyAt d (coefficient8 (readPoly d x)) := by
  let a := flagPart τ d
  let b := chartPart d (by omega)
  have le : Frame.words Universal.U d ≤ (a-b).ker.map (degree Gr.scheme 0 d).subtype := by
    apply (AddSubgroup.closure_le _).mpr
    intro y hy
    obtain ⟨w,hw,rfl⟩ := Grass.word_as_list (show Word Universal.U d y from hy)
    have hw' := listWord_degree Universal.U w
    rw [hw] at hw'
    refine ⟨⟨_,hw'⟩,AddMonoidHom.mem_ker.mpr (sub_eq_zero.mpr ?_),rfl⟩
    exact agreement τ w hw hd
  obtain ⟨v,hv,rfl⟩ := le hx
  exact sub_eq_zero.mp (AddMonoidHom.mem_ker.mp hv)

#check agreement_span
#print axioms agreement_span
end H4.Stacks433.Eighth.ComplexModel
end
