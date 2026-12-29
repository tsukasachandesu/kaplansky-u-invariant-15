import H4ExcIso

/-!
# 例外因子は中心の上の射影束

中心の各点が、中心を n+1 個の座標で切り出すエタール座標近傍をもつとき、
例外因子から中心への射は、直線束 `O(-E)` の制限も込めて相対射影空間の局所自明化
`Fiber.Charts` をもつ。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hironaka Desingularization.Blowup
open H4.LM H4.LM.Bertini H4.LM.LogModel H4.Generic.Cycles
open H4.Stacks433.Homogeneous H4.Work.T04.Hyperplane H4.Work.T06
namespace H4.Stacks433.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)} {K : X.IdealSheafData}

namespace Data
variable {X₁ Y Z : Scheme.{0}} (D : Data K X₁ Y Z) [IsIntegral X₁] {n : ℕ}

/-- 例外因子の部分の上の直線束 `O(-E)`。 -/
def line : Line Y := (idealLine D.G).pull D.i

/-- 中心の一つの座標近傍の上での相対射影空間の自明化。 -/
theorem chart_piece (C : CentreChart p K n) :
    ∃ j : D.P C ⟶ Y,
      IsPullback j (pullback.snd (projectiveMap k n) (D.base C)) D.g (D.ZU C).ι ∧
      Nonempty (Frames.FrameChange ((frames D.line).pull j)
        ((bundle (𝟙 (projectiveSpace k n))).pull (pullback.fst (projectiveMap k n) (D.base C)))) := by
  have := D.Ψ_iso C
  refine ⟨inv (D.Ψ C) ≫ₘ (D.YU C).ι, ?_, ?_⟩
  · refine (isPullback_morphismRestrict D.g (D.ZU C)).flip.of_iso (asIso (D.Ψ C)) (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · simp only [Iso.refl_hom, Category.comp_id, asIso_hom, IsIso.hom_inv_id_assoc]
      rfl
    · rw [Iso.refl_hom, Category.comp_id, asIso_hom, Ψ_snd]
      rfl
  · refine change_of_standard (L := D.line) (s := read (inv (D.Ψ C)) (D.σ C)) _ _ ?_ ?_
    · intro r
      rw [line, ← Line.pull_comp, Category.assoc]
      have h := (C.τ_section D.hπ D.G r).read (inv (D.Ψ C) ≫ₘ D.sY C) (fun t => D.sY_mem C _)
      rw [σ, ← read_comp]
      exact h
    · have h := (D.f_same C).base (inv (D.Ψ C))
      rw [std_read, ← D.Ψ_fst C, IsIso.inv_hom_id_assoc] at h
      exact h

/-- 例外因子は中心の上の射影束である。 -/
theorem charts (hC : ∀ z : Z, ∃ C : CentreChart p K n, D.ι z ∈ C.U)
    {q : Z ⟶ Spec (.of k)} (hq : D.ι ≫ₘ p = q) :
    Fiber.Charts q D.g (frames D.line) n := by
  subst hq
  choose C hC using hC
  have cov : TopologicalSpace.IsOpenCover (fun z => D.ZU (C z)) := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hC x⟩
  refine ⟨Z.openCoverOfIsOpenCover (fun z => D.ZU (C z)) cov, fun z => ?_⟩
  exact D.chart_piece (C z)

#print axioms chart_piece
#print axioms charts
end Data
end H4.Stacks433.Exceptional
end
