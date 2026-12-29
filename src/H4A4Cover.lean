import H4A4Atlas
import H4A4Smooth

/-! # 微分基底を持つ開集合が定める有向被覆 -/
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

namespace Covered
variable (c : Covered p n) (i : P ⟶ X)

def cover (c : Covered p n) (i : P ⟶ X) : P.OpenCover.{0} where
  I₀ := {V : P.Opens // ∃ F : Frame p n, V ≤ i ⁻¹ᵁ F.V}
  X a := a.val.toScheme
  f a := a.val.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun y => ?_,fun _ => inferInstance⟩
    obtain ⟨F,h⟩ := c (i y)
    exact ⟨⟨i ⁻¹ᵁ F.V,F,le_rfl⟩,⟨y,h⟩,rfl⟩

instance order : Preorder (c.cover i).I₀ :=
  Preorder.lift fun a => ((c.cover i).f a).opensRange

theorem basis :
    TopologicalSpace.Opens.IsBasis (Set.range fun a => ((c.cover i).f a).opensRange) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro O y hy
  obtain ⟨F,h⟩ := c (i y)
  let V : P.Opens := O ⊓ i ⁻¹ᵁ F.V
  let a : (c.cover i).I₀ := ⟨V,F,inf_le_right⟩
  refine ⟨_,⟨a,rfl⟩,⟨⟨y,hy,h⟩,rfl⟩,?_⟩
  change V.ι.opensRange ≤ O
  rw [Scheme.Opens.opensRange_ι]
  exact inf_le_left

instance directed : (c.cover i).LocallyDirected :=
  Scheme.Cover.LocallyDirected.ofIsBasisOpensRange (by intros; exact Iff.rfl) (c.basis i)

def atlas (q : P ⟶ Spec (.of k)) : Atlas p q i (c.cover i) n where
  piece a := by
    change {V : P.Opens // ∃ F : Frame p n, V ≤ i ⁻¹ᵁ F.V} at a
    let F := a.property.choose
    exact Classical.choice (Piece.exists_piece (a.val.ι ≫ₘ q) (a.val.ι ≫ₘ i) F
      (fun y => a.property.choose_spec y.property))

end Covered
#print axioms Covered.atlas

end H4.Stacks433.Cotangent
end
