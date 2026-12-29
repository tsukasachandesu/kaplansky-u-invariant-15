import H4A6Intersection
import H4BPort

/-! # B　標数零の滑らかな底での核公式と生成元の次数公式 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A6
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [CompactSpace P]

section
variable {A : Type*} [AddCommGroup A] [Module (ZMod 8) A]
    {C : Corrected p A} {d : ℤ} (R : C.Reduction)

omit [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P] in
/-- 核公式から任意の像の解消について次数公式を回収する。 -/
theorem degree_of_kernel (r : Resolution p)
    (h : (C.M d).toAddSubgroup ⊓ R.red.ker = C.multiples d) :
    C.DegreeFormula r d := by
  intro W hw
  have gen (Y : Source p) (hy : Corrected.codim Y = d) : C.gen Y ∈ (C.M d).toAddSubgroup := by
    change C.gen Y ∈ C.M d
    exact Submodule.subset_span ⟨Y,0,by decide,by simp [hy],by simp⟩
  rw [← h]
  refine ⟨(C.M d).toAddSubgroup.sub_mem (gen W hw) ?_,?_⟩
  · by_cases hz : W.degree = 0
    · rw [hz,zero_smul]
      exact AddSubgroup.zero_mem _
    apply AddSubgroup.zsmul_mem
    exact gen _ ((codim_model r W.image).trans ((pointCodim_image W hz).trans hw))
  · change R.red (C.gen W - W.degree • C.gen (r.model W.image)) = 0
    rw [map_sub,map_zsmul,R.on_gen,R.on_gen,
      (r.model W.image).degree_eq_of_birational (r.dim _) (r.birational _),
      one_smul,r.image,sub_self]

end

variable (r : Resolution p) (d : ℤ)

theorem of_degree (deg : (corrected (chernData (models p)).terms).DegreeFormula r d) :
    (corrected (chernData (models p)).terms).Formula r d :=
  B.formula (intersection d).specialization.divisorLaw deg

/-- 交叉条件、対数解消および主因子についての追加入力は不要。 -/
theorem kernel_iff_degree :
    let C := corrected (chernData (models p)).terms
    let R := reduction (chernData (models p)).terms
    (C.M d).toAddSubgroup ⊓ R.red.ker = C.multiples d ↔ C.DegreeFormula r d :=
  ⟨degree_of_kernel _ r,fun deg => (of_degree r d deg).kernel _⟩

theorem of_pencil {S : Set (Decorated p)}
    (bundle : ∀ w ∈ S, integral (charts (p:=p)) d w ∈
      (corrected (chernData (models p)).terms).multiples d)
    (h : Pencil.Models S r d) : (corrected (chernData (models p)).terms).Formula r d :=
  Pencil.formula_of_intersection (intersection d) bundle h (IAS.principalization r).log
    (fun W => Work.T03.norm_formula p W.f)

#print axioms kernel_iff_degree
#print axioms of_pencil
end H4.Stacks433.A6
end
