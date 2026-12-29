import H4EulerPlaneFlat
import H4EulerPlaneLevels
import H4EulerSixChange

/-! # 六段で引き戻した整数 Segre 作用と Chern 作用 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Diagonal
open H4.LM H4.Work.T04.Hyperplane H4.Work.T05 H4.Work.T05.Infinity
open H4.Work.T05.OnFiber H4.Work.T06
open H4.Stacks433.Two.Six.Local
namespace H4.Stacks433.EulerGeometry.Grass
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.LM.Corrected
variable {n : ℕ} (a : Level n)

theorem level_projection (n : ℕ) (h : n ≤ 6) :
    Smooth (level n h).s.π ∧ GeometricallyIntegral (level n h).s.π := by
  induction n with
  | zero =>
    change Smooth (𝟙 Gr.scheme) ∧ GeometricallyIntegral (𝟙 Gr.scheme)
    refine ⟨inferInstance,⟨?_⟩⟩
    intro K _ g T f t pb
    have : IsIso t := pb.isIso_snd_of_isIso
    exact IsIntegral.of_isIso (inv t)
  | succ n ih =>
    let i : I := ⟨n,by omega⟩
    let a := level n (by omega)
    let r := standardChoice (i:=i) a.good
    have hπ : Smooth a.s.π ∧ GeometricallyIntegral a.s.π := ih _
    have := hπ.1
    have := hπ.2
    have : Smooth (Work.T05.project a.s) := by
      have : Smooth (family a).projective := (family a).charts.smooth
      change Smooth (family a).π
      rw [← affine_base]
      infer_instance
    change Smooth ((r.complement.ι ≫ₘ Work.T05.project a.s) ≫ₘ a.s.π) ∧
      GeometricallyIntegral ((r.complement.ι ≫ₘ Work.T05.project a.s) ≫ₘ a.s.π)
    refine ⟨inferInstance,Compactification.open_step _ _ _ ?_⟩
    constructor
    intro y
    obtain ⟨v,hv⟩ := in_complement r (ground a) (ambient_rank a.s i h) y
    exact ⟨v,by rw [Scheme.Hom.comp_apply,hv,Flag.projection]⟩

variable [Smooth a.s.π] [GeometricallyIntegral a.s.π]
    [Smooth (ground a)] (q : QuasiProjective (ground a))

omit [Smooth (ground a)] in
theorem rho : a.ρ = flatPull a.s.π 0 := by
  apply ext_prime
  intro x
  obtain ⟨y,hy,top,ey⟩ := a.pulls x
  have h : y = Flag.liftPoint a.s.π x :=
    (Specializes.antisymm ((Flag.le_lift _ _ _).mpr hy.le)
      (top _ (Flag.projection _ _).le)).eq.symm
  rw [ey,h,flatPull_prime]

#print axioms level_projection
#print axioms rho


abbrev S := Infinity.series (up (family a) (projective_qp a q))
  (H (family a) (projective_qp a q)) (down (family a) (projective_qp a q))

theorem segre (m : ℕ) (x : CH Gr.scheme 0) :
    a.ρ (Two.Universal.U m x) = S a q m (a.ρ x) := by
  let z := family a
  have := a.flat
  obtain ⟨u,sq,⟨c⟩⟩ := Two.Universal.Change.square Two.Universal.plane (family a) a.s.π
    (Category.comp_id _)
  have h := pull_moment Two.Universal.space (z.source (projective_qp a q))
    (g:=a.s.π) (f:=u) sq (F:=Two.Universal.O1) (G:=z.O1) c 0 (6+m) x
  rw [rho,Two.Universal.U,Projective.segre _ _ Two.Universal.charts]
  exact h

theorem subbundle (m : ℕ) (x : CH Gr.scheme 0) :
    a.ρ (LM.Moments.chern Two.Universal.U m x) =
      LM.Moments.chern (S a q) m (a.ρ x) :=
  LM.Moments.chern_natural _ _ _ (segre a q) m x

#print axioms subbundle

end H4.Stacks433.EulerGeometry.Grass
end
