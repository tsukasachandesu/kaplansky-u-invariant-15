import H4DeformPrincipal

/-! # Total transform and correction on the same principalization -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.LM.Truncated H4.Stacks433 H4.Stacks433.A3 H4.Work.T06
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (V : Source p) {I : V.Y.IdealSheafData} {E : List V.Y.IdealSheafData}
    (s : MarkedSeq (V.f ≫ₘ p) I E)

/-- Accumulate the exceptional factors of the controlled transform. The product uses
pullbacks, not strict transforms of the preceding exceptional divisors. -/
theorem total_factor (i : ℕ) (hi : i ≤ s.length) :
    ∃ D : (s.obj i).IdealSheafData, I.comap (s.structMap i) = D * s.ideal i ∧
      ∀ x : s.obj i, ∃ (U : (s.obj i).affineOpens) (a : Γ(s.obj i,U.1)),
        x ∈ U.1 ∧ D.ideal U = Ideal.span {a} := by

  induction i with
  | zero =>
    refine ⟨1, by rw [one_mul,s.ideal_zero], ?_⟩
    intro x
    obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ (⊤ : (s.obj 0).Opens) from trivial)
    exact ⟨⟨U,hU⟩,1,hx,by simp [Scheme.IdealSheafData.one_eq_top]⟩
  | succ i ih =>
    obtain ⟨D,he,hD⟩ := ih (Nat.le_of_succ_le hi)
    let g := s.blowupMap i
    refine ⟨D.comap g * (s.center i).comap g, ?_, ?_⟩
    · rw [BlowupSeq.structMap_succ, Scheme.IdealSheafData.comap_comp, he,
        Scheme.IdealSheafData.comap_mul, ← s.ideal_succ i hi, mul_assoc]
      rfl
    intro x
    obtain ⟨U,a,hx,ha⟩ := hD (g x)
    obtain ⟨W,b,hy,_,hb⟩ := (s.isBlowup_blowupMap i hi).1 x
    obtain ⟨T,hT,ht,le⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ (g ⁻¹ᵁ U.1 ⊓ W.1) from ⟨hx,hy⟩)
    let R : (s.obj (i+1)).affineOpens := ⟨T,hT⟩
    have h1 : R.1 ≤ g ⁻¹ᵁ U.1 := fun _ h => (le h).1
    have h2 : R ≤ W := fun _ h => (le h).2
    refine ⟨R, (g.appLE U.1 T h1).hom a *
      ((s.obj (i+1)).presheaf.map (homOfLE h2).op).hom b,ht,?_⟩
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      Scheme.IdealSheafData.comap_ideal_eq_map_appLE D g U R h1,
      ← ((s.center i).comap g).map_ideal h2, ha, hb, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton]
    exact Ideal.span_singleton_mul_span_singleton _ _

theorem iso_off : IsIso (s.topMap ∣_ I.support.compl) := by
  apply isIso_restrict_topMap_of_centersOver s.toBlowupSeq (I.support : Set V.Y) _ disjoint_compl_left
  intro i hi x hx
  obtain ⟨D, he, _⟩ := total_factor V s i hi.le
  apply Scheme.IdealSheafData.mem_support_comap.mp
  rw [he]
  exact Scheme.IdealSheafData.support_antitone ((Scheme.IdealSheafData.mul_le_left _ _).trans
    (s.ideal_vanishes i hi)) hx

variable [CharZero k]

/-- Principalize away from the generic point, keeping the chain over the original base. -/
theorem principal_chain (I : V.Y.IdealSheafData) (off : genericPoint V.Y ∉ I.support) :
    ∃ (U : Source p) (g : U.Y ⟶ V.Y), g ≫ₘ V.f = U.f ∧ IsProper g ∧
      IsIso (g ∣_ I.support.compl) ∧ IsLocallyGeneratedByNonZeroDivisor (I.comap g) ∧
      U.dim = V.dim ∧ ∀ ls : List (Line V.Y),
      Chain {w | B.ParityPencil.Projective w} ⟨U, ls.map (Line.pull g)⟩ ⟨V, ls⟩ := by
  have := isNoetherian_of_locallyOfFiniteType (V.f ≫ₘ p)
  have hn : NonzeroOnComponents I := by
    rw [nonzeroOnComponents_iff, irreducibleComponents_eq_singleton]
    rintro _ (rfl : _ = Set.univ) h
    exact off (h (Set.mem_univ _))
  let s := kollarPrincipalization k V.Y (V.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
  have done : s.ideal s.length = ⊤ := isPrincAlg_kollarPrincipalization.final_eq_top
    k V.Y (V.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
  let U := level V s hn s.length le_rfl
  let g : U.Y ⟶ V.Y := s.topMap
  let W : V.Y.Opens := I.support.compl
  have hi : IsIso (g ∣_ W) := iso_off V s
  let x : g ⁻¹ᵁ W := inv (g ∣_ W) (⟨genericPoint V.Y,off⟩ : W)
  have : Nonempty (g ⁻¹ᵁ W) := ⟨x⟩
  refine ⟨U,g,rfl,(level_geometry V s hn s.length le_rfl).2.1,hi,?_,?_,
    level_chain V s hn s.length le_rfl⟩
  · have nz : NonzeroOnComponents (I.comap g) := by
      rw [nonzeroOnComponents_iff, irreducibleComponents_eq_singleton]
      rintro _ (rfl : _ = Set.univ) h
      exact x.2 (Scheme.IdealSheafData.mem_support_comap.mp (h (Set.mem_univ x.val)))
    obtain ⟨D,he,hD⟩ := total_factor V s s.length le_rfl
    rw [done, ← Scheme.IdealSheafData.one_eq_top, mul_one] at he
    intro y
    obtain ⟨T,a,hy,ha⟩ := hD y
    have : Nonempty T.1 := ⟨⟨y,hy⟩⟩
    have : IsIntegral (s.obj s.length) := U.integral
    have e : (I.comap g).ideal T = Ideal.span {a} := by rw [show I.comap g = D from he,ha]
    refine ⟨T,a,hy,mem_nonZeroDivisors_of_ne_zero ?_,e⟩
    intro h
    apply stalkIdeal_ne_bot_of_nonzeroOnComponents _ nz y
    rw [stalkIdeal_eq_map_germ _ _ T hy,e,h,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.map_bot]
  · have := isIntegral_of_isOpenImmersion (g ⁻¹ᵁ W).ι
    unfold Source.dim
    rw [genericHeightOpen (U.f ≫ₘ p) (g ⁻¹ᵁ W).ι,
      genericHeightOpen (V.f ≫ₘ p) ((g ∣_ W) ≫ₘ W.ι)]

variable [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]

/-- The total transform is Cartier on the very model for which the difference is `vγ`. -/
theorem principal_difference (M : H4.Work.T06.Models p) (I : V.Y.IdealSheafData)
    (off : genericPoint V.Y ∉ I.support) :
    let C := corrected (chernData M).terms
    ∃ (U : Source p) (g : U.Y ⟶ V.Y), g ≫ₘ V.f = U.f ∧ IsProper g ∧
      IsIso (g ∣_ I.support.compl) ∧ IsLocallyGeneratedByNonZeroDivisor (I.comap g) ∧
      ∃ γ : C.M (Corrected.codim V + 3), C.gen U - C.gen V = C.v γ.val := by
  obtain ⟨U,g,hg,hp,hi,hc,hd,h⟩ := principal_chain V I off
  have eq : Corrected.codim U = Corrected.codim V := by unfold Corrected.codim; rw [hd]
  exact ⟨U,g,hg,hp,hi,hc,chain_difference M eq rfl (h [])⟩

#check @principal_difference
#print axioms total_factor
#print axioms principal_chain
#print axioms principal_difference
end H4.LM.Corrected.Pencil.Deformation
end
