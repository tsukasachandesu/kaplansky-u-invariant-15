import H4EulerEnvelopeSection
import H4EulerRecoverGroup

/-!
# 閉包上の補正類はアフィン部分で底から来る

先頭座標が単元なので、射影束の正次数の項は三成分とも同時に消える。
-/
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
open H4.Generic.Cycles.Low H4.Generic.Cycles.Diagonal H4.LM.Truncated H4.Work.T06
variable [CharZero K] [IsIntegral z.Y] [Smooth z.field] [AlgebraicGeometry.IsNoetherian z.Y]
    [QuasiCompact z.field] (q : QuasiProjective z.field)
    (𝒰 : Scheme.OpenCover.{0} z.Y) (C : ∀ i, z.Chart r (𝒰.f i))

abbrev line := Work.T04.asLine (O1 z)

omit [CharZero K] [IsIntegral z.Y] [Smooth z.field] [AlgebraicGeometry.IsNoetherian z.Y]
    [QuasiCompact z.field] in
theorem closure_qp (h : QuasiProjective z.field) :
    QuasiProjective (projective z ≫ₘ z.field) := by
  obtain ⟨d,f,hf,eq⟩ := projectiveAmbient_of_qp z.field h n
  exact ⟨d,(embed z).imageι ≫ₘ f,inferInstance,by rw [Category.assoc,eq]; rfl⟩

def space (h : QuasiProjective z.field) (𝒱 : Scheme.OpenCover.{0} z.Y)
    (D : ∀ i, z.Chart r (𝒱.f i)) : Source z.field := by
  have a := charts z 𝒱 D
  have : Smooth (projective z) := a.smooth
  have : GeometricallyIntegral (projective z) := a.integral
  have : IsProper (projective z) := a.property _ (properProjectiveMap K r)
  exact { Y := closure z
          f := projective z
          integral := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (projective z)
          qp := closure_qp z h }

instance space_smooth : Smooth (space z q 𝒰 C).f := (charts z 𝒰 C).smooth
instance space_integral : GeometricallyIntegral (space z q 𝒰 C).f := (charts z 𝒰 C).integral

theorem restrict_value {d : ℤ} {v : Carrier (closure z)}
    (hv : v ∈ (corrected (H4.Stacks433.B.canonical ((space z q 𝒰 C).f ≫ₘ z.field))).M d) :
    letI := opened z 𝒰 C
    ∃ x ∈ (corrected (H4.Stacks433.B.canonical z.field)).M d,
      Work.T06.lift (openChow (affine z) 8) v =
        Work.T06.lift ((openChow (affine z) 8).comp (pullB (space z q 𝒰 C) 8)) x := by
  let B := space z q 𝒰 C
  have a := charts z 𝒰 C
  have : Smooth B.f := a.smooth
  have : GeometricallyIntegral B.f := a.integral
  have := opened z 𝒰 C
  apply Recovery.affine_value B (line z) a (openChow (affine z) 8) _ hv
  intro w
  have : AlgebraicGeometry.IsNoetherian (closure z) := source_noetherian z.field B
  have := source_noetherian z.field B
  change openChow (affine z) 8 (Work.T06.first (Work.T04.asLine (O1 z)) B.qp 8 w) = 0
  rw [Work.T04.first_asLine]
  exact section_zero _ B.qp (O1 z) _ _ (unit_affine z) _ _

#print axioms space
#print axioms restrict_value

end Packet

end H4.Stacks433.EulerGeometry.Envelope
end
