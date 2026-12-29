import H4DeformAtlas

/-! # The correction difference for a smooth-centre blowup -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open H4.LM H4.LM.Truncated H4.Stacks433 H4.Stacks433.A3 H4.Work.T06
open Desingularization.Blowup
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {U V : Source p}

/-- The inverse image of the given component is integral, hence is exactly the given
prime. Its product charts use the original `r`, without choosing a new projection. -/
theorem all_exceptional_charts (p : P ⟶ Spec (.of k)) : AllExceptionalCharts p := by
  intro V D J hc _ M π _ hπ e C hC he Z i r _ hi hiZ hr _ _
  let q := (ambient V).f ≫ₘ p
  have hs := centre_smooth V J (smooth_of_snc (V.f ≫ₘ p) hc)
  have nz : NonzeroOnComponents (centreIdeal V J) := by
    rw [nonzeroOnComponents_iff, irreducibleComponents_eq_singleton]
    rintro _ (rfl : _ = Set.univ) h
    exact (zeroPrime V).generic_away (centre_support_le V J (h (Set.mem_univ _)))
  let j := i ≫ₘ centreι V J
  have hj : centreIdeal V J ≤ j.ker := i.le_ker_comp _
  have : IsIntegral (pullback π j) := DeformationAtlas.integral_preimage (p := q)
    (DeformationAtlas.ofSquare hπ hj (IsPullback.of_hasPullback π j)) nz
  have sq := component_of_integral_preimage (Z := Z) hC he i r hr
  let A := DeformationAtlas.ofSquare hπ hj sq
  have base : A.ι ≫ₘ q = Z.f ≫ₘ p := by
    change (i ≫ₘ J.subschemeι ≫ₘ zeroSection V) ≫ₘ (down V ≫ₘ V.f) ≫ₘ p = _
    rw [← hiZ]
    simp only [Category.assoc]
    rw [← Category.assoc (zeroSection V), zeroSection_down, Category.id_comp]
  rw [← base]
  exact ⟨A.line, _, DeformationAtlas.charts (p := q) A nz⟩

variable {D J : V.Y.IdealSheafData}

theorem snc_chain (g : U.Y ⟶ V.Y) (hg : g ≫ₘ V.f = U.f)
    (hb : WeakFactorisation.IsBlowup g J) (hc : WeakFactorisation.IsSNCCentre D J)
    (ls : List (Line V.Y)) :
    Chain {w | B.ParityPencil.Projective w} ⟨U,ls.map (Line.pull g)⟩ ⟨V,ls⟩ := by
  exact projective_chain g hg hb hc (all_exceptional_charts p V D J hc) ls

variable [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]

/-- A smooth-centre blowup changes the generator by `v` times a single class,
without a weak factorisation, a connectedness requirement or a dimension hypothesis. -/
theorem blowup_difference (M : H4.Work.T06.Models p) (g : U.Y ⟶ V.Y) (hg : g ≫ₘ V.f = U.f)
    (hb : WeakFactorisation.IsBlowup g J) (hc : WeakFactorisation.IsSNCCentre D J) :
    let C := corrected (chernData M).terms
    ∃ γ : C.M (Corrected.codim V + 3), C.gen U - C.gen V = C.v γ.val := by
  have hn := LocallyOfFiniteType.isLocallyNoetherian (V.f ≫ₘ p)
  obtain ⟨x, hx⟩ := Relative.off_center (U := U) (V := V) hb
  have small : (J.support : Set V.Y) ≠ Set.univ := fun h =>
    hx (.inr (h.symm ▸ Set.mem_univ x))
  obtain ⟨_, W, _, hd, hi⟩ := isIntegral_and_exists_dense_isIso_restrict _ _ g J hb small
  have : Nonempty (g ⁻¹ᵁ W).toScheme := hd.nonempty.to_subtype
  have := isIntegral_of_isOpenImmersion (g ⁻¹ᵁ W).ι
  have eq : Corrected.codim U = Corrected.codim V := by
    unfold Corrected.codim Source.dim
    rw [genericHeightOpen (U.f ≫ₘ p) (g ⁻¹ᵁ W).ι,
      genericHeightOpen (V.f ≫ₘ p) ((g ∣_ W) ≫ₘ W.ι)]
  exact chain_difference M eq rfl (snc_chain g hg hb hc [])

#check @all_exceptional_charts
#check @blowup_difference
#print axioms all_exceptional_charts
#print axioms snc_chain
#print axioms blowup_difference
end H4.LM.Corrected.Pencil.Deformation
