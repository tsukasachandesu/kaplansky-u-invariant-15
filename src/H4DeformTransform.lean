import H4DeformSNC
import H4DeformInfinity
import ResolutionCharZero.Charts.BlowupTotalTransform
import ResolutionCharZero.Charts.SNCBlowup
import ResolutionCharZero.Charts.SmoothDivisorOps
import ResolutionCharZero.Coordinates.SNCPrependHypersurface
import ResolutionCharZero.Coordinates.SmoothDivisorChart
import ResolutionCharZero.Principalization.DivisorReduction.GoingUpFactorSplit
import ResolutionCharZero.Derivations.DivisorComponents

/-! # Scheme-theoretic total transforms in the deformation pencil -/
open AlgebraicGeometry CategoryTheory Hironaka TopologicalSpace
open H4.LM Desingularization.Blowup H4.Work.T04.Hyperplane
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} (V : Source p)

private theorem fibre_smooth {W : Source p} (d : LogModel.Prime W)
    (hp : ∀ t : d.c.D.Y, ∃ (U : W.Y.affineOpens) (a : Γ(W.Y,U.1)),
      d.c.i t ∈ U.1 ∧ d.c.i.ker.ideal U = Ideal.span {a}) :
    IsSmoothDivisor (W.f ≫ₘ p) d.c.i.ker := by
  let i := d.c.i
  have hi := d.c.closed
  have hs : (i.ker.support : Set W.Y) = Set.range i := by
    rw [Scheme.Hom.support_ker, i.isClosedMap.isClosed_range.closure_eq]
  constructor
  · intro x
    by_cases hx : x ∈ (i.ker.support : Set W.Y)
    · obtain ⟨t, rfl⟩ : x ∈ Set.range i := hs ▸ hx
      obtain ⟨U, a, ht, ha⟩ := hp t
      have : Nonempty U.1 := ⟨⟨i t, ht⟩⟩
      refine ⟨U, a, ht, mem_nonZeroDivisors_of_ne_zero ?_, ha⟩
      intro e
      have nz : NonzeroOnComponents i.ker := by
        rw [nonzeroOnComponents_iff, irreducibleComponents_eq_singleton]
        rintro _ (rfl : _ = Set.univ) h
        exact d.generic_away (hs ▸ h (Set.mem_univ _))
      apply stalkIdeal_ne_bot_of_nonzeroOnComponents i.ker nz (i t)
      rw [stalkIdeal_eq_map_germ _ _ U ht, ha, e, Ideal.span_singleton_eq_bot.mpr rfl,
        Ideal.map_bot]
    · obtain ⟨U, hU, hy, h⟩ := exists_isAffineOpen_mem_and_subset
        (show x ∈ (⟨_,i.ker.support.isClosed.isOpen_compl⟩ : W.Y.Opens) from hx)
      refine ⟨⟨U,hU⟩, 1, hy, one_mem _, ?_⟩
      rw [Ideal.span_singleton_one]
      exact ideal_eq_top_of_forall_not_mem_support i.ker _ (fun _ hm => h hm)
  · apply (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) i.toImage _).mp
    change Smooth (i.toImage ≫ₘ i.imageι ≫ₘ W.f ≫ₘ p)
    rw [← Category.assoc, i.toImage_imageι, ← Category.assoc, d.c.overBase]
    exact d.c.D.smooth

theorem zero_smooth : IsSmoothDivisor ((ambient V).f ≫ₘ p) (zeroSection V).ker := by
  apply fibre_smooth (zeroPrime V)
  intro t
  have hx := mem_ix V (zeroSection V t)
  have h : zeroSection V t ∈ patch (param V) 0 := by
    generalize ix V _ = j at hx
    fin_cases j
    · exact hx
    · exact (zero_not_last V t hx).elim
  obtain ⟨U, hU, ht, hle⟩ := exists_isAffineOpen_mem_and_subset h
  exact ⟨⟨U,hU⟩, _, ht, fibre_ideal V hU hle⟩

theorem infinity_smooth : IsSmoothDivisor ((ambient V).f ≫ₘ p) (infinitySection V).ker := by
  apply fibre_smooth (infinityPrime V)
  intro t
  have hx := mem_ix V (infinitySection V t)
  have h : infinitySection V t ∈ patch (param V) 1 := by
    generalize ix V _ = j at hx
    fin_cases j
    · exact (infinity_not_zero V t hx).elim
    · exact hx
  obtain ⟨U, hU, ht, hle⟩ := exists_isAffineOpen_mem_and_subset h
  exact ⟨⟨U,hU⟩, _, ht, infinity_fibre_ideal V hU hle⟩

variable [CharZero k] {D J : V.Y.IdealSheafData}

/-- Choose coordinates for the smooth centre and exchange one parameter for
an equation of the smooth zero fibre containing it. -/
theorem centre_snc (h : WeakFactorisation.IsSNCCentre D J) :
    HasSNCWith ((ambient V).f ≫ₘ p) (centreIdeal V J) [(zeroSection V).ker] := by
  have := centre_smooth V J (smooth_of_snc (V.f ≫ₘ p) h)
  exact hasSNCWith_cons_of_le _ _ _ []
    (isSNCPosition_singleton_of_isSmoothDivisor _ _ (zero_smooth V))
    (hasSNCWith_nil_of_smooth _ _) (by rw [centreIdeal_eq_sup]; exact le_sup_left)

variable {M : Source p} {π : M.Y ⟶ total V}

/-- The exceptional multiplicity is one everywhere, even for disconnected centres. -/
theorem zero_total_transform (h : WeakFactorisation.IsSNCCentre D J)
    (hπ : IsBlowupAlongIdealSheaf π (centreIdeal V J)) :
    (zeroSection V).ker.comap π = strictTransform π (centreIdeal V J) (zeroSection V).ker *
      exceptionalIdeal π (centreIdeal V J) := by
  let T : MarkedTriple := ⟨k, total V, (ambient V).f ≫ₘ p, ⊤, 1, [(zeroSection V).ker]⟩
  have nz : NonzeroOnComponents (⊤ : (total V).IdealSheafData) := by
    intro C hC sub
    obtain ⟨x, hx⟩ := hC.1.nonempty
    simpa using sub hx
  have valid : T.Valid := by
    refine ⟨?_, ?_, nz, le_rfl, ?_, ?_,
      isSNCPosition_singleton_of_isSmoothDivisor _ _ (zero_smooth V)⟩ <;>
      dsimp [T] <;> infer_instance
  have hs := centre_smooth V J (smooth_of_snc (V.f ≫ₘ p) h)
  apply eq_of_locally_restrictIdeal_eq
  intro x
  obtain ⟨U, n, hx, _, hn, he⟩ := blowup_total_transform_of_valid T valid (centreIdeal V J)
    hs (centre_snc V h) M.Y π hπ (zeroSection V).ker (List.mem_singleton_self _) x
  have one : n = 1 := hn.mpr ⟨⊤, trivial, fun _ hz =>
    (zeroSection V).range_subset_ker_support (centre_support_le V J hz.1)⟩
  rw [one, pow_one] at he
  refine ⟨U, hx, ?_⟩
  rw [restrictIdeal_mul]
  exact he

theorem zero_strict_smooth (h : WeakFactorisation.IsSNCCentre D J)
    (hπ : IsBlowupAlongIdealSheaf π (centreIdeal V J)) (hover : π ≫ₘ (ambient V).f = M.f) :
    IsSmoothDivisor (M.f ≫ₘ p) (strictTransform π (centreIdeal V J) (zeroSection V).ker) := by
  have := isNoetherian_of_locallyOfFiniteType (M.f ≫ₘ p)
  have hs := isSNCPosition_strictTransform_boundary_cons _ π _ _ [] hπ
    (isSNCPosition_singleton_of_isSmoothDivisor _ _ (zero_smooth V)) (centre_snc V h)
  rw [← Category.assoc, hover] at hs
  exact ((isSNCPosition_iff _ _).mp hs).1 _ List.mem_cons_self

omit [CharZero k] in
/-- Away from the centre strict and total transforms agree. Over the centre
both ideals are the unit ideal since the infinity fibre misses the centre. -/
theorem infinity_total_transform (J : V.Y.IdealSheafData) (π : M.Y ⟶ total V) :
    (infinitySection V).ker.comap π = strictTransform π (centreIdeal V J) (infinitySection V).ker := by
  have := isNoetherian_of_locallyOfFiniteType (M.f ≫ₘ p)
  let A := (infinitySection V).ker.comap π
  let E := (centreIdeal V J).comap π
  apply eq_of_locally_restrictIdeal_eq
  intro x
  by_cases hx : x ∈ E.support
  · have hxa : x ∉ A.support := by
      dsimp [A, E] at hx ⊢
      rw [Scheme.IdealSheafData.support_comap] at hx ⊢
      intro ha
      have hm : π x ∈ ((infinitySection V).ker.support : Set (total V)) := ha
      rw [Scheme.Hom.support_ker, (infinitySection V).isClosedMap.isClosed_range.closure_eq] at hm
      exact Set.disjoint_left.mp (disjoint_fibres V) (centre_support_le V J hx) hm
    let U : M.Y.Opens := ⟨_, A.support.isClosed.isOpen_compl⟩
    refine ⟨U, hxa, le_antisymm (Scheme.IdealSheafData.comap_mono _
      (totalTransform_le_strictTransform _ _ _)) ?_⟩
    suffices A.comap U.ι = ⊤ from le_top.trans this.ge
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    exact le_bot_iff.mp fun z hz => (z.2 hz).elim
  · let U : M.Y.Opens := ⟨_, E.support.isClosed.isOpen_compl⟩
    exact ⟨U, hx, (comap_strictTransform_of_disjoint π _ _ U disjoint_compl_left).symm⟩

theorem infinity_strict_smooth (hπ : IsBlowupAlongIdealSheaf π (centreIdeal V J))
    (hover : π ≫ₘ (ambient V).f = M.f) :
    IsSmoothDivisor (M.f ≫ₘ p) (strictTransform π (centreIdeal V J) (infinitySection V).ker) := by
  have hs : Smooth (π ≫ₘ (ambient V).f ≫ₘ p) := by
    rw [← Category.assoc, hover]
    exact M.smooth
  rw [← infinity_total_transform V (M := M), ← hover, Category.assoc]
  apply isSmoothDivisor_comap_of_isBlowup _ _ _ _ hπ (infinity_smooth V)
  rw [Scheme.Hom.support_ker, (infinitySection V).isClosedMap.isClosed_range.closure_eq]
  exact (disjoint_fibres V).mono_left (centre_support_le V J)

#check @centre_snc
#check @zero_total_transform
#check @zero_strict_smooth
#check @infinity_strict_smooth
#print axioms centre_snc
#print axioms zero_total_transform
#print axioms infinity_total_transform
#print axioms zero_strict_smooth
#print axioms infinity_strict_smooth
end H4.LM.Corrected.Pencil.Deformation
