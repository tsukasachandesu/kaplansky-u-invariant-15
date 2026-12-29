import H4Eq10FixedFlag

/-! # 指数と Brauer 制限を保つ同一の旗での式 (10) -/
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
variable {f : K₀ →+* F}

def Transfer (f : K₀ →+* F) {E : Type} [Field E] (e : F →+* E) (g : E →+* K) : Prop :=
  let p := g.comp e
  ∀ γ : (C (e.comp f)).M 5, ∃ (z : (C f).M 2) (U : (C (p.comp f)).M 2)
    (P : Carrier (model (p.comp f))),
    let y := restrictAll (baseRes (e.comp f) g 8) γ.val
    Formula (baseRes f p 8) z.val U.val P y ∧
    restrictAll (baseRes f p 8) z.val = (2:ℤ) • U.val + (C (p.comp f)).v y

theorem fixed_transfer (s : Fin 16 → F) (hs : Aniso s)
    [Fact (∀ t : Rat14 F, t^2 ≠ rad s + 0*t)]
    (D : H4Index.Indices f s) (d : Fin 8 → D.L) (hd : ∀ i, d i ≠ 0)
    (iso : (Diag fun i => D.g (algebraMap F (Quad s) (s i))).IsometryEquiv (four d)) :
    Transfer f (algebraMap F (Quad s)) D.g := by
  intro γ
  obtain ⟨z,U,P,h⟩ := eq10_polar s hs D d hd iso γ
  exact ⟨z,U,P,h,h.transfer⟩

/-- D の選択は γ に先立つ。チャートの体条件も異方性から作る。 -/
theorem eq10_indexed (hist : Reached F f) (s : Fin 16 → F) (hs : Aniso s) :
    letI := charZero_stage f
    letI : Fact (∀ t : Rat14 F, t^2 ≠ rad s + 0*t) :=
      chart_field (m:=13) s (anisotropic_coeff_ne_zero s hs)
    ∃ D : H4Index.Indices f s, Nonempty D.LastChart ∧
      let e := algebraMap F (Quad s)
      let p := D.g.comp e
      ChartPath (Quad s) D.L D.g [14,12,10] ∧ ChartPath F D.L p [16,14,12,10] ∧
      IndexBound D.L 3 (EvenAlg (fun i => p (Kap15.coeff f i))) ∧
      H4Brauer.Restriction (coeff_ne f) p ∧
      ∃ d : Fin 8 → D.L, (∀ i, d i ≠ 0) ∧
        Nonempty ((Diag fun i => p (s i)).IsometryEquiv (four d)) ∧ Transfer f e D.g := by
  have := charZero_stage f
  have : Fact (∀ t : Rat14 F, t^2 ≠ rad s + 0*t) :=
    chart_field (m:=13) s (anisotropic_coeff_ne_zero s hs)
  obtain ⟨D,hl,d,hd,⟨iso⟩⟩ := H4Index.indicesWithFour hist hs
  obtain ⟨bound,res⟩ := both_flags hist D.kRun.path
  exact ⟨D,hl,D.tail.path,D.kRun.path,bound,(H4Brauer.restriction_iff (coeff_ne f) _).mpr res,
    d,hd,⟨iso⟩,fixed_transfer s hs D d hd iso⟩

#check eq10_indexed
#print axioms fixed_transfer
#print axioms eq10_indexed
end H4.Stacks433.Eq10
end
