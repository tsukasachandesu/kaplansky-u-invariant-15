import H4ExcBundle
import H4DeformComponent

/-! # Projective charts above an integral part of the centre

The number of coordinates of the smooth centre can vary between components.
First prove integrality of the inverse image without fixing this number, then
read it from the generic fibre. The line is the restriction of the ambient ideal line.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open H4.LM H4.LM.ProjectiveBaseChange H4.Work.T06 H4.Generic.Cycles
open H4.Stacks433.Exceptional Desingularization.Blowup
namespace H4.Stacks433.DeformationAtlas
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {X X₁ Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)}
  {K : X.IdealSheafData} {n : ℕ}
  [CharZero k] [Smooth p] [Smooth (K.subschemeι ≫ₘ p)]

/-- A nonzero ideal on each component rules out an empty set of parameters. -/
theorem chart_at (nz : NonzeroOnComponents K) (x : X) (hx : x ∈ K.support) :
    ∃ (n : ℕ) (C : CentreChart p K n), x ∈ C.U := by
  obtain ⟨U, m, c, S, hxU, hU, hK⟩ := exists_chart_restrictIdeal_eq_coordIdeal p K x hx
  have pos : 0 < S.card := by
    by_contra! h
    have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    apply stalkIdeal_ne_bot_of_nonzeroOnComponents K nz x
    rw [stalkIdeal_eq_map_germ K x ⟨U, hU⟩ hxU, c.ideal_eq_span_coord hU K S hK, hempty]
    simp
  exact ⟨S.card - 1, ⟨U, hU, m, c, S, hK, by omega⟩, hxU⟩

variable [IsIntegral X₁] (D : Exceptional.Data K X₁ Y Z)

include p in
theorem property (nz : NonzeroOnComponents K) (Q : MorphismProperty Scheme.{0})
    [IsZariskiLocalAtTarget Q] [Q.IsStableUnderBaseChange]
    (hQ : ∀ m, Q (projectiveMap k m)) : Q D.g := by
  let U := fun c : Σ m, CentreChart p K m => D.ZU c.2
  have cover : iSup U = ⊤ := by
    refine top_unique fun z _ => Opens.mem_iSup.mpr ?_
    have hz := Scheme.IdealSheafData.support_antitone D.hι
      (D.ι.range_subset_ker_support (Set.mem_range_self z))
    obtain ⟨m, C, hC⟩ := chart_at (p := p) nz _ hz
    exact ⟨⟨m, C⟩, hC⟩
  apply IsZariskiLocalAtTarget.of_iSup_eq_top U cover
  rintro ⟨m, C⟩
  have := D.Ψ_iso C
  change Q (D.gU C)
  rw [← D.Ψ_snd C, MorphismProperty.cancel_left_of_respectsIso (P := Q)]
  exact MorphismProperty.pullback_snd _ _ (hQ m)

include p D in
theorem integral_preimage [IsIntegral Z] (nz : NonzeroOnComponents K) : IsIntegral Y := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) (IsIntegral ·) :=
    ⟨fun e hX => have := hX; IsIntegral.of_isIso e.hom⟩
  have : IsZariskiLocalAtTarget @GeometricallyIntegral := by
    rw [GeometricallyIntegral.eq_geometrically]; infer_instance
  have : GeometricallyIntegral D.g := property (p := p) D nz _ (fun _ => inferInstance)
  have : Smooth D.g := property (p := p) D nz _ (Cotangent.smooth_projective k)
  have := LocallyOfFiniteType.isLocallyNoetherian (D.ι ≫ₘ p)
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian D.g

section
variable [IsIntegral Z] [IsIntegral Y]

omit [CharZero k] in
/-- One nonempty product chart determines the relative dimension. -/
theorem chart_dimension {q : Z ⟶ Spec (.of k)} [LocallyOfFiniteType q]
    {g : Y ⟶ Z} [LocallyOfFiniteType g] (U : Z.Opens) (z : Z) (hz : z ∈ U)
    {j : pullback (projectiveMap k n) (U.ι ≫ₘ q) ⟶ Y}
    (sq : IsPullback j (pullback.snd _ _) g U.ι) :
    (Order.height (genericPoint Y)).toNat = (Order.height (genericPoint Z)).toNat + n := by
  let x := genericPoint Z
  let L := Z.residueField x
  let b := Z.fromSpecResidueField x
  have hr : Set.range b ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t, rfl⟩
    change Z.fromSpecResidueField x t ∈ U
    rw [Z.fromSpecResidueField_apply]
    exact (genericPoint_specializes z).mem_open U.isOpen hz
  let u := IsOpenImmersion.lift U.ι b hr
  let t := U.ι ≫ₘ q
  let φ := (Spec.preimage (u ≫ₘ t)).hom
  have outer : IsPullback (projectiveSpaceBaseChangeMap φ n) (projectiveMap L n)
      (projectiveMap k n) (u ≫ₘ t) := by
    rw [← Spec.map_preimage (u ≫ₘ t)]
    exact isPullback_projectiveSpaceOfDim φ n
  have pb := (outer.of_right' (IsPullback.of_hasPullback _ _)).paste_horiz sq
  rw [show u ≫ₘ U.ι = b from IsOpenImmersion.lift_fac ..] at pb
  obtain ⟨a, ha⟩ : ∃ a, IsPullback a (projectiveMap L n) g b := ⟨_, pb⟩
  have : IsPreimmersion a := MorphismProperty.of_isPullback ha.flip inferInstance
  have hov := Fiber.over_of_square ha (Z.fromSpecResidueField_apply x)
  have dim := Fiber.height (p := q) hov (Fiber.degree_of_square ha)
  have dom : g (genericPoint Y) = x := by
    have h := (genericPoint_specializes (a (genericPoint _))).map g.continuous
    rw [hov.image] at h
    exact (Specializes.antisymm h (genericPoint_specializes _)).eq
  obtain ⟨w, hw⟩ := (hov _).mpr dom
  have eq : a (genericPoint _) = genericPoint Y := by
    apply (Specializes.antisymm _ (genericPoint_specializes _)).eq
    exact hw ▸ (genericPoint_specializes w).map a.continuous
  change Order.height (a (genericPoint _)) = Order.height (genericPoint Z) + n at dim
  rw [eq, ResidueHeight.tr_point q, ← ENat.natCast_add] at dim
  rw [dim, ResidueHeight.tr_point q, ENat.toNat_natCast, ENat.toNat_natCast]

theorem charts (nz : NonzeroOnComponents K) :
    Fiber.Charts (D.ι ≫ₘ p) D.g (frames D.line)
      ((Order.height (genericPoint Y)).toNat - (Order.height (genericPoint Z)).toNat) := by
  have : Smooth D.g := property (p := p) D nz _ (Cotangent.smooth_projective k)
  apply D.charts (p := p) _ rfl
  intro z
  have hz := Scheme.IdealSheafData.support_antitone D.hι
    (D.ι.range_subset_ker_support (Set.mem_range_self z))
  obtain ⟨m, C, hC⟩ := chart_at (p := p) nz _ hz
  obtain ⟨j, sq, _⟩ := D.chart_piece C
  have eq := chart_dimension (q := D.ι ≫ₘ p) (n := m) (D.ZU C) z hC sq
  rw [eq, Nat.add_sub_cancel_left]
  exact ⟨C, hC⟩
end

variable {π : X₁ ⟶ X} {i : Y ⟶ X₁} {ι : Z ⟶ X} {g : Y ⟶ Z}

/-- Use the universal property of the actual square, not a pointwise lift. -/
def ofSquare (hπ : IsBlowupAlongIdealSheaf π K) [IsClosedImmersion ι]
    (hι : K ≤ ι.ker) (sq : IsPullback i g π ι) : Exceptional.Data K X₁ Y Z := by
  have : IsClosedImmersion i := MorphismProperty.of_isPullback sq.flip inferInstance
  exact {
    π := π
    hπ := hπ
    G := (exists_gens hπ.1).some
    i := i
    ι := ι
    hι := hι
    lift := fun h z w => ⟨_, sq.lift_fst h z w⟩
    g := g
    hg := sq.w.symm }

#print axioms chart_dimension
#print axioms charts
#print axioms integral_preimage
#print axioms ofSquare
end H4.Stacks433.DeformationAtlas
end
