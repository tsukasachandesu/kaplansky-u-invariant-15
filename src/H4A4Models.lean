import H4A4Cover
import H4A4Embedding
import H4A4Geometry
import H4A4Universal

/-! # 滑らかな整スキームの余接商の射影化と A4 の二つの模型 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

section
variable {q : P ⟶ Spec (.of k)} {i : P ⟶ X} {𝒰 : P.OpenCover.{0}}
    [Category.{0} 𝒰.I₀] [𝒰.LocallyDirected] [Quiver.IsThin 𝒰.I₀] (A : Atlas p q i 𝒰 n)
    [IsIntegral P] [Smooth q] [QuasiCompact q]

/-- 貼り合わせたスキーム、商直線、普遍性および準射影性を一括して供給する。 -/
def Atlas.projectivization (A : Atlas p q i 𝒰 n) (qp : H4.LM.QuasiProjective q) (c : Covered p n) :
    Projectivization p q i := by
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace q
  have : CompactSpace A.total := QuasiCompact.compactSpace_of_compactSpace A.π
  let L := A.quotient.choose
  let b := A.quotient.choose_spec.choose
  have rep := A.universal b A.quotient.choose_spec.choose_spec
  let W : Source q := {
    Y := A.total
    f := A.π
    qp := quasi_projective qp A.π i c b rep }
  exact {
    space := W
    smooth := A.smooth
    integral := A.geometric
    hyperplane := L
    quotient := b
    universal := rep }

end

variable (p) [IsIntegral X] [Smooth p]

def projectivize (q : P ⟶ Spec (.of k)) [IsIntegral P] [Smooth q] [QuasiCompact q]
    (i : P ⟶ X) (qp : H4.LM.QuasiProjective q) : Projectivization p q i :=
  ((covered p).atlas i q).projectivization qp (covered p)

/-- 源の余接束と底からの引き戻しに同じ構成を適用する。 -/
def models : Models p := fun W =>
  (projectivize (W.f ≫ₘ p) (W.f ≫ₘ p) (𝟙 W.Y) W.qp,
   projectivize p (W.f ≫ₘ p) W.f W.qp)

theorem cap_of_smooth [CharZero k] (W : Source p) (i : ℕ) (z : CH W.Y 0) :
    letI := H4.LM.source_noetherian p W
    reduce 8 (A3.act (W.f ≫ₘ p) 0 (A4.virtualTangent (models p) W) i z) =
      cap (models p) A3.projections W i (reduce 8 z) :=
  cap_reduce p (models p) W i z

#print axioms models
#print axioms cap_of_smooth

end H4.Stacks433.Cotangent
end
