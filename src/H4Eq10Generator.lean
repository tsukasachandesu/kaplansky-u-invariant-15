import H4Eq10Geometric
import H4Eq10Prepare
import H4Eq10Model
import H4Eq10Degree
import H4Eq10Base
import H4Eq10Span

/-! # 各源での二式と固定した体拡大への降下 -/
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
open H4.Generic.IncidenceChart H4.Stacks433.EulerGeometry H4.LM.BaseChange

variable [CharZero F] [CharZero K] (f : K₀ →+* F) (s : Fin 16 → F)
    [hn : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand s + 0*t)]
    (g : Chart s →+* K)

theorem generator (hs : ∀ i, s i ≠ 0)
    (hg : ChartPath (Chart s) K g [14,12,10])
    (hp : ChartPath F K (g.comp (algebraMap F (Chart s))) [16,14,12,10])
    (d : Fin 8 → K) (hd : d 0 ≠ 0)
    (A : (Fin 16 → K) ≃ₗ[K] (Axis → K))
    (eq : ∀ x, quad d (A x) = Diag (fun i => g (algebraMap F (Chart s) (s i))) x)
    (hit : A (fun i => g (standard s i)) = pole K) :
    let e := algebraMap F (Chart s)
    let p := g.comp e
    ∀ a : Source (proj (e.comp f)),
      Witness (proj f) (proj (p.comp f)) (baseRes f p 8) (codim a - 3)
        (restrictAll (baseRes (e.comp f) g 8) ((group (proj (e.comp f))).gen a)) := by
  intro e p a
  obtain ⟨b,flat,pre,hb,hv,hq⟩ := model_point s hs
  obtain ⟨W,Y,B,j,r,L,c,i,sq,sa,cw,cy,dim,hc,sp,onq,hi,base,pt⟩ :=
    prepare f e g hg hp b hb (standard s) hv s hq (chart_degree (m:=13) s) a
  obtain ⟨U,R,hz,hU⟩ := geometric Y B base dim A _ hd eq _ hit c hc sp onq pt
  have deg : codim a - 3 = codim W + 11 := by omega
  have deg' : codim a - 3 = codim Y + 11 := by omega
  have mem : cut W L ∈ (group (proj f)).M (codim a - 3) := by
    rw [deg]
    exact cut_mem W L
  refine ⟨⟨_,mem⟩,⟨U.val,by rw [deg']; exact U.property⟩,R,?_⟩
  rw [base_gen (e.comp f) g a B sa]
  change Formula _ (cut W L) U.val _ _
  unfold Formula
  rw [base_cut f p W Y sq]
  exact ⟨hz,hU⟩

#print axioms generator
end H4.Stacks433.Eq10
end
