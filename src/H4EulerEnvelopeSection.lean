import H4EulerEnvelopeOpen

/-! # 正則な切断が消えない開部分で第一 Chern 作用は消える -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Matrix
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Homogeneous H4.Work.T04.Hyperplane
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Envelope
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000
variable {k : Type} [Field k] {m n r : ℕ} {X Y S T Z D : Scheme.{0}}
open H4.Work.T05.OnFiber.Compactification
namespace Packet
attribute [local instance] Packet.noeth Packet.reduced MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] (z : Packet K n)
open H4.Generic.Cycles.Low H4.Work.T04

theorem section_zero [Infinite k] [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (qp : QuasiProjective f)
    (L : Cycles.Frames X) (s : L.Section) (a : T ⟶ X) [IsPreimmersion a] [Flat a]
    (hs : ∀ x : T, IsUnit (s.eqn (a x))) (m : ℤ) (v : CH X m) :
    openChow a m (Work.T04.first L m qp v) = 0 := by
  suffices (openChow a m).comp (Work.T04.first L m qp) = 0 from DFunLike.congr_fun this v
  apply ext_prime
  intro y
  change openChow a m (Work.T04.first L m qp (prime m y)) = 0
  rw [Work.T04.first_prime]
  by_cases h : y ∈ Set.range a
  · obtain ⟨u,rfl⟩ := h
    rw [← L.firstPrime_eq m s (hs u)]
    let D := s.data (a u) (hs u)
    change openChow a m (cl m D.cycle) = 0
    suffices Low.onOpen a D.cycle = 0 by rw [openChow_cl,this,map_zero]
    ext w
    change D.cycle (a w) = 0
    by_cases e : a w ⋖ a u
    · rw [D.atPoint e]
      have h₁ : Ideal.span {D.eqn (a w)} = ⊤ := Ideal.span_singleton_eq_top.mpr (hs w)
      simp [colength,h₁]
    exact D.away e
  change openChow a m (cl m (L.frameCycle y)) = 0
  suffices Low.onOpen a (L.frameCycle y) = 0 by rw [openChow_cl,this,map_zero]
  ext w
  exact L.frameAway (fun e => h (generalization_mem a e.1.le))

theorem unit_affine (y : z.X) :
    IsUnit ((sectionAt (homogeneous z) 0).eqn (affine z y)) := by
  apply (nonvanishing _ _ _).mpr
  exact ⟨pointAt z y,congrArg (fun f : z.X ⟶ H4.LM.projectiveSpace K n => f y) (affine_right z).symm⟩

#print axioms section_zero
#print axioms unit_affine

end Packet

end H4.Stacks433.EulerGeometry.Envelope
end
