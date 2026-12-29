import H4Eq10Generator
import H4D5Canonical
import H4FlagIndices

/-! # 選んだ一つの旗に対し、任意の補正類について二式を同時に証明する -/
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
open QuadraticMap
abbrev C (f : K₀ →+* F) := corrected (D5.terms @D5.allModels f)

variable {f : K₀ →+* F} (s : Fin 16 → F) (hs : Aniso s)
    [hn : Fact (∀ t : Rat14 F, t^2 ≠ rad s + 0*t)]
    (D : H4Index.Indices f s) (d : Fin 8 → D.L) (hd : ∀ i, d i ≠ 0)
    (iso : (Diag fun i => D.g (algebraMap F (Quad s) (s i))).IsometryEquiv (four d))

include hs hd iso in
theorem eq10_polar :
    let e := algebraMap F (Quad s)
    let p := D.g.comp e
    ∀ γ : (C (e.comp f)).M 5, ∃ (z : (C f).M 2) (U : (C (p.comp f)).M 2)
      (P : Carrier (model (p.comp f))),
      Formula (baseRes f p 8) z.val U.val P (restrictAll (baseRes (e.comp f) D.g 8) γ.val) := by
  intro e p γ
  have := charZero_stage f
  have : CharZero D.L := (RingHom.charZero_iff p.injective).mp inferInstance
  have fact : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m:=13) s + 0*t) := hn
  let v : Fin 16 → D.L := fun i => D.g (standard (m:=13) s i)
  have hv : v ≠ 0 := by
    intro h
    have t := congrFun h (Fin.last 15)
    change D.g (standard (m:=13) s (Fin.last (13+2))) = 0 at t
    rw [standard_last,map_one] at t
    exact one_ne_zero t
  have nz := anisotropic_coeff_ne_zero s hs
  have he : Diag (fun i => p (s i)) v = 0 := by
    have z := congrArg D.g (standard_quad (m:=13) (a:=s) nz)
    simpa only [Diag,weightedSumSquares_apply,smul_eq_mul,pow_two,map_sum,map_mul,map_zero,p,e,
      RingHom.comp_apply,v] using! z
  obtain ⟨A,hit,eq⟩ := aim (fun i => p (s i)) (fun i => (map_ne_zero p).mpr (nz i)) d iso v hv he
  exact transfer_span (p:=proj f) (q:=proj (p.comp f)) (u:=proj (e.comp f))
    (r:=baseRes f p 8) (g:=baseRes (e.comp f) D.g 8)
    (fun a _ _ _ => Eq10.generator f s D.g nz D.tail.path D.kRun.path d (hd 0) A eq hit a) γ

include hs hd iso in
theorem eq10_transfer :
    let e := algebraMap F (Quad s)
    let p := D.g.comp e
    ∀ γ : (C (e.comp f)).M 5, ∃ (z : (C f).M 2) (U : (C (p.comp f)).M 2),
      restrictAll (baseRes f p 8) z.val =
        (2 : ℤ) • U.val + (C (p.comp f)).v (restrictAll (baseRes (e.comp f) D.g 8) γ.val) := by
  intro e p γ
  obtain ⟨z,U,P,h⟩ := eq10_polar s hs D d hd iso γ
  exact ⟨z,U,h.transfer⟩

#check eq10_transfer
#print axioms eq10_polar
#print axioms eq10_transfer
end H4.Stacks433.Eq10
end
