import H4TowerScalarStep

/-! # 次数公式の代わりに、第八行の一つの準同型を降ろす

OpenAI, FunctionFieldBSD/LeadingCoefficient/Bases.lean, Index.lift_hom
(0364b3e, lines 79–83) と H4SeedModule の降下を twoMap に適用する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.LM.BaseChange H4.Work.T09 H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Work.T10 H4.Work.T10.Family H4.Work.T17 H4.CommonField
open H4.Stacks433.Eighth.ComplexModel
namespace H4.Stacks433.TowerScalar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
attribute [local instance] noethStage stageIntegral
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}
    {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ} {ρ : E →+* ℂ}

open Kap15.LowFlag
variable (h : σ.comp f = H4.CommonField.root τ) (k : ZMod 8)
local notation "t₀" => D5.terms @D5.allModels f

private def lastMap : Carrier (model f) →+ ZMod 8 :=
  AddMonoidHom.mk' (fun x => k * test h 8 x.2.2)
    (by intros; rw [Prod.snd_add,Prod.snd_add,map_add,mul_add])

/-- 主因子と次数公式を補正群全体に対して示す代わりに、通常の CH² に
第八行の数値を降ろす。必要性も成立する。 -/
theorem kernel_iff_descent :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) f, x.val.1 = 0 → k * test h 8 x.val.2.2 = 0) ↔
    (∃ ψ : CH (model f) 8 →+ ZMod 8,
      ∀ a : Source (proj f), codim a = 2 →
        ψ (a.degree • prime 8 a.image) = k * test h 8 (t₀ a).2) ∧
    (∀ γ ∈ (corrected t₀).M 5, (2*k) * test h 8 γ.2.1 = 0) := by
  let C := corrected t₀
  let r := twoMap (reduction t₀)
  let b := lastMap h k
  have v (γ : Carrier (model f)) : b (C.v γ) = -((2*k) * test h 8 γ.2.1) := by
    change k * test h 8 ((-2:ℤ) • γ.2.1) = _
    rw [map_zsmul,zsmul_eq_mul,Int.cast_neg,Int.cast_ofNat]
    ring
  constructor
  · intro zero
    have ker (x : C.M 2) (hx : x.val.1 = 0) : b x.val = 0 :=
      zero ((identify t₀).symm x) hx
    refine ⟨?_,fun γ hγ => ?_⟩
    · let u := b.comp (C.M 2).subtype.toAddMonoidHom
      have incl : r.ker ≤ u.ker := fun x hx => ker x
        (congrArg Subtype.val (show r x = 0 from hx))
      have onto : Function.Surjective r := twoMap_onto (reduction t₀) (resolve f)
      obtain ⟨a,ea⟩ := (r.liftOfSurjective onto).symm.surjective ⟨u,incl⟩
      have eq : ∀ x, a (r x) = u x := DFunLike.congr_fun (congrArg Subtype.val ea)
      let g := uniform_of_dimension_formula (Low.graded_of_finiteType (proj f))
      let p : CH (model f) 8 →+ Two (model f) :=
        (projectCH g 8 2).codRestrict _ (projectCH_mem g 8 2)
      refine ⟨a.comp p,fun y hy => ?_⟩
      let x : C.M 2 := ⟨C.gen y,Submodule.subset_span ⟨y,0,by decide,by simpa using hy,by simp⟩⟩
      have ep : p (y.degree • prime 8 y.image) = r x :=
        Subtype.ext (projectCH_fix g (r x).property)
      exact (congrArg a ep).trans (eq x)
    · exact neg_eq_zero.mp ((v γ).symm.trans (ker ⟨C.v γ,C.v_mem 2 hγ⟩ rfl))
  rintro ⟨⟨ψ,gen⟩,tail⟩ x hx
  let δ := ψ.comp (reduction t₀).red - b
  have le : (C.M 2).toAddSubgroup ≤ δ.ker := by
    refine C.M_le 2 _ (fun y hy => sub_eq_zero.mpr (gen y hy)) ?_
    rintro _ ⟨γ,hγ,rfl⟩
    change ψ 0 - b (C.v γ) = 0
    rw [map_zero,v,tail γ hγ,neg_zero,sub_zero]
  have e : ψ x.val.1 - b x.val = 0 := le (identify t₀ x).property
  exact (sub_eq_zero.mp e).symm.trans ((congrArg ψ hx).trans (map_zero ψ))

#check kernel_iff_descent
#print axioms kernel_iff_descent
end H4.Stacks433.TowerScalar
end
