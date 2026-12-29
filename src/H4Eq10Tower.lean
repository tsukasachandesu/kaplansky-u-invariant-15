import H4Eq10Read

/-! # 分裂体と塔の三つの読み取りに同一の代表元を使う -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open Kap15 Kap15.Hilbert Kap15.PfTenKNWittSplitting
open H4.Generic H4.Generic.Cycles H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T10 H4.Work.T10.Family H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
attribute [local instance] noethStage stageIntegral
variable {F K : Type} [Field F] [Field K]
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal H4.Work.T09 H4.CommonField
open H4.Stacks433.Eighth.ComplexModel H4.Stacks433.TowerScalar
variable {E : Type} [Field E] {f : K₀ →+* F} {e : F →+* E} {g : E →+* K}
    {τ : Symmetric.F →+* ℂ} {ρ : K →+* ℂ}

abbrev M₂ (f : K₀ →+* F) := Family.M₂ (@D5.terms @D5.allModels) f

def Readout (f : K₀ →+* F) (e : F →+* E) (g : E →+* K)
    (h : ρ.comp ((g.comp e).comp f) = H4.CommonField.root τ) : Prop :=
  let p := g.comp e
  ∀ γ : (C (e.comp f)).M 5, ∃ (z : M₂ f) (U : M₂ (p.comp f)) (P : Carrier (model (p.comp f))),
    let y := restrictAll (baseRes (e.comp f) g 8) γ.val
    let a := restrictAll (toTarget (σ:=ρ.comp p) (f:=f) h 8) z.val
    let b := restrictAll (toTarget h 8) U.val
    let c := restrictAll (toTarget (σ:=ρ.comp g) (f:=e.comp f) h 8) γ.val
    Formula (baseRes f p 8) z.val U.val P y ∧
    restrictAll (baseRes f p 8) z.val = (2:ℤ) • U.val + timesV _ y ∧
    a = (2:ℤ) • b + timesV _ c ∧
    H4.CommonField.raw (@D5.terms @D5.allModels) (topTests τ) (σ:=ρ.comp p) h z =
      (2:ℤ) • H4.CommonField.raw (@D5.terms @D5.allModels) (topTests τ) h U +
        Direct.probe (topTests τ) (timesV _ c) ∧
    value (σ:=ρ.comp p) (f:=f) h z.val =
      2 * value h U.val - 2 * test (σ:=ρ.comp g) (f:=e.comp f) h 8 γ.val.2.1

theorem Transfer.read (t : Transfer f e g)
    (h : ρ.comp ((g.comp e).comp f) = H4.CommonField.root τ) : Readout f e g h := by
  intro γ
  obtain ⟨z,U,P,formula,eq⟩ := t γ
  exact ⟨(identify _).symm z,(identify _).symm U,P,formula,eq,
    bar_transfer (e:=e) (g:=g) h eq,triple_transfer (e:=e) (g:=g) h eq,
    value_transfer (e:=e) (g:=g) h eq⟩

/-- 固定した埋め込みを旗体に延長して使う場合。 -/
theorem eq10_over (hist : Reached F f) (s : Fin 16 → F) (hs : Aniso s)
    [Fact (∀ t : Rat14 F, t^2 ≠ rad s + 0*t)]
    (D : H4Index.Indices f s) (d : Fin 8 → D.L) (hd : ∀ i, d i ≠ 0)
    (iso : (Diag fun i => D.g (algebraMap F (Quad s) (s i))).IsometryEquiv (four d))
    (σ : F →+* ℂ) (hσ : σ.comp f = H4.CommonField.root τ) :
    let e := algebraMap F (Quad s)
    let p := D.g.comp e
    ∃ (ρ : D.L →+* ℂ) (h : ρ.comp (p.comp f) = H4.CommonField.root τ),
      ρ.comp p = σ ∧ Readout f e D.g h := by
  intro e p
  obtain ⟨ρ,hr,h⟩ := extend_embedding hist p D.kRun.path σ hσ
  exact ⟨ρ,h,hr,(fixed_transfer s hs D d hd iso).read h⟩

/-- 旗と複素埋め込みを一度選べば、任意の γ で全ての等式が成り立つ。 -/
theorem eq10_tower (hist : Reached F f) (s : Fin 16 → F) (hs : Aniso s) :
    letI := charZero_stage f
    letI : Fact (∀ t : Rat14 F, t^2 ≠ rad s + 0*t) :=
      chart_field (m:=13) s (anisotropic_coeff_ne_zero s hs)
    ∃ D : H4Index.Indices f s, Nonempty D.LastChart ∧
      let e := algebraMap F (Quad s)
      let p := D.g.comp e
      IndexBound D.L 3 (EvenAlg (fun i => p (Kap15.coeff f i))) ∧
      H4Brauer.Restriction (coeff_ne f) p ∧
      ∃ (τ : Symmetric.F →+* ℂ) (ρ : D.L →+* ℂ) (h : ρ.comp (p.comp f) = H4.CommonField.root τ),
        Readout f e D.g h := by
  have := charZero_stage f
  have : Fact (∀ t : Rat14 F, t^2 ≠ rad s + 0*t) :=
    chart_field (m:=13) s (anisotropic_coeff_ne_zero s hs)
  obtain ⟨D,hl,_,path,bound,res,_,_,_,t⟩ := eq10_indexed hist s hs
  obtain ⟨τ,ρ,h⟩ := common_embedding hist path
  exact ⟨D,hl,bound,res,τ,ρ,h,t.read h⟩

#check eq10_tower
#print axioms eq10_over
#print axioms eq10_tower
end H4.Stacks433.Eq10
end
