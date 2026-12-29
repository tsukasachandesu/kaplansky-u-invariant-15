import H4EulerIncidenceAtlas
import H4Work09GrNumbers

/-! # 射影閉包を経た制限と通常の Gr からの制限の一致 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
open Matrix OAI.NumberTheory.BirchSwinnertonDyer.Matrix
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Envelope.Incidence
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 430000
open H4.LM
variable {X Y T : Scheme.{0}}
open H4.Generic.Cycles H4.Generic.Cycles.Low H4.Generic.Cycles.Product
open H4.LM.Truncated H4.LM.IAS H4.Work.T06

theorem open_pull {Z : Scheme.{0}}
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian Z]
    [AlgebraicGeometry.IsNoetherian X] (p : X ⟶ Y) [Smooth p] [GeometricallyIntegral p]
    (j : Z ⟶ X) [IsPreimmersion j] [Flat j]
    (q : Z ⟶ Y) [Flat q] [LocallyOfFinitePresentation q]
    (r : ℕ) (h : Frame.Rank q r) (e : j ≫ₘ p = q) (m : ℤ) (x : CH Y 0) :
    openChow j m (flatPull p m (reduce m x)) = reduce m (h.pull x) := by
  suffices (((openChow j m).comp (flatPull p m)).comp (reduce m)) = (reduce m).comp h.pull
    from DFunLike.congr_fun this x
  apply ext_prime
  intro y
  obtain ⟨z,hz,maxz,hc⟩ := pulls_rank h y
  have comp (t : Z) : p (j t) = q t := congrArg (fun f : Z ⟶ Y => f t) e
  have hj : j z = Flag.liftPoint p y := by
    have le : j z ≤ Flag.liftPoint p y := (Flag.le_lift p _ _).mpr (by rw [comp,hz])
    obtain ⟨w,hw⟩ := generalization_mem j le
    have e' : q w = y := by rw [← comp,hw,Flag.projection]
    refine (Specializes.antisymm le ?_).eq.symm
    rw [← hw]
    exact (maxz w e'.le).map j.continuous
  change openChow j m (flatPull p m (prime m y)) = reduce m (h.pull (prime 0 y))
  rw [flatPull_prime,← hj,openChow_prime,hc]
  rfl

local instance packet_int : IsIntegral packet.Y := Gr.integral
local instance packet_sm : Smooth packet.field := Gr.smooth_gr
local instance packet_nc : AlgebraicGeometry.IsNoetherian packet.Y :=
  inferInstanceAs (AlgebraicGeometry.IsNoetherian Gr.scheme)
local instance packet_c : QuasiCompact packet.field := inferInstanceAs (QuasiCompact Gr.structureMap)
abbrev compact := packet.closure
abbrev incl : Gr.atlas.total ⟶ compact := packet.affine
abbrev down : compact ⟶ Gr.scheme := packet.projective
abbrev space : Source Gr.structureMap := packet.space Two.Plucker.qp Gr.cover localChart

instance open_incl : IsOpenImmersion incl := packet.opened Gr.cover localChart
instance smooth_down : Smooth down := (packet.charts Gr.cover localChart).smooth
instance geom_down : GeometricallyIntegral down := (packet.charts Gr.cover localChart).integral
instance noeth_compact : AlgebraicGeometry.IsNoetherian compact := source_noetherian Gr.structureMap space

theorem triangle : incl ≫ₘ down = Gr.atlas.bundle := packet.affine_base

abbrev grPull (m : ℤ) := (openChow incl m).comp (flatPull down m)
abbrev fiberPull (m : ℤ) := (openChow (inclusion Gr.π) m).comp (grPull m)

theorem gr_reduce (m : ℤ) (x : CH Gr.scheme 0) :
    grPull m (reduce m x) = reduce m (Gr.atlas.rank.pull x) :=
  open_pull down incl Gr.atlas.bundle 99 Gr.atlas.rank triangle m x

theorem fiber_reduce (m : ℤ) (x : CH Gr.scheme 0) :
    fiberPull m (reduce m x) = reduce m (Gr.restrictCH x) := by
  rw [fiberPull,AddMonoidHom.comp_apply,gr_reduce]
  obtain ⟨z,hz⟩ := cl_surj 0 (Gr.atlas.rank.pull x)
  change openChow (inclusion Gr.π) m _ = reduce m (openChow (inclusion Gr.π) 0 (Gr.atlas.rank.pull x))
  rw [← hz]
  rfl

#print axioms open_pull
#print axioms fiber_reduce


abbrev overQ : compact ⟶ Spec (.of ℚ) := down ≫ₘ Gr.structureMap
abbrev restrictFiber (m : ℤ) := (openChow (inclusion Gr.π) m).comp (openChow incl m)

instance compact_int : IsIntegral compact := space.integral
instance compact_sm : Smooth overQ := space.smooth
instance compact_qc : QuasiCompact overQ := space.compact

/-- 一本の補正類を取り、三成分すべてに同じ入射束の制限を用いる。 -/
theorem descend {d : ℤ} {v : Carrier compact}
    (hv : v ∈ (corrected (H4.Stacks433.B.canonical overQ)).M d) :
    ∃ x ∈ (corrected (H4.Stacks433.B.canonical Gr.structureMap)).M d,
      Work.T06.lift (restrictFiber 8) v = Work.T06.lift (fiberPull 8) x := by
  obtain ⟨x,hx,he⟩ := packet.restrict_value Two.Plucker.qp Gr.cover localChart hv
  refine ⟨x,hx,?_⟩
  exact congrArg (Work.T06.lift (openChow (inclusion Gr.π) 8)) he

#print axioms descend

end H4.Stacks433.EulerGeometry.Envelope.Incidence
end
