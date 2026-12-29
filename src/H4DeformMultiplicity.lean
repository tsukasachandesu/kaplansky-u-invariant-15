import H4DeformFirst

/-! # Counting the exceptional factors at a point, including repetitions -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.LM.LogModel H4.Stacks433 H4.Work.T06 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

/-- A product of order one has exactly one nonunit factor, counted in the list. -/
theorem one_factor {R α : Type*} [CommRing R] [IsLocalRing R]
    (l : List α) (a : α → R) (p : α → Bool) (hp : ∀ e, p e = true ↔ ¬ IsUnit (a e))
    (hne : (l.map fun e => Ideal.span {a e}).prod ≠ ⊤)
    (h : ¬ (l.map fun e => Ideal.span {a e}).prod ≤ IsLocalRing.maximalIdeal R ^ 2) :
    (l.filter p).length = 1 := by
  have bound (s : List α) : (s.map fun e => Ideal.span {a e}).prod ≤
      IsLocalRing.maximalIdeal R ^ (s.filter p).length := by
    induction s with
    | nil => simp
    | cons e es ih =>
      rw [List.map_cons, List.prod_cons]
      by_cases he : p e = true
      · rw [List.filter_cons_of_pos he, List.length_cons, pow_succ']
        exact Ideal.mul_mono (IsLocalRing.le_maximalIdeal
          (fun eq => (hp e).mp he (Ideal.span_singleton_eq_top.mp eq))) ih
      · rw [List.filter_cons_of_neg he]
        exact Ideal.mul_le_right.trans ih
  have lt : (l.filter p).length < 2 := by
    by_contra! ge
    exact h ((bound l).trans (Ideal.pow_le_pow_right ge))
  have nz : (l.filter p).length ≠ 0 := by
    intro hz
    have no := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hz)
    apply hne
    rw [← Ideal.one_eq_top]
    apply List.prod_eq_one
    intro J hJ
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hJ
    rw [Ideal.one_eq_top, Ideal.span_singleton_eq_top]
    exact not_not.mp fun ha => no e he ((hp e).mpr ha)
  omega

section
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (V : Source p) {I : V.Y.IdealSheafData} {E : List V.Y.IdealSheafData}
    (s : MarkedSeq (V.f ≫ₘ p) I E) (hn : NonzeroOnComponents I) (L : PrimeLists V s hn)

theorem exceptional_order (i : Fin s.length) (y : s.obj (i.val+1))
    (hy : y ∈ (s.exceptional i.val).support) : orderAt (s.exceptional i.val) y = 1 := by
  let q := s.structMap (i.val+1) ≫ₘ V.f ≫ₘ p
  have : Smooth q := s.smooth_structMapOver _ i.isLt
  have hd : IsSmoothDivisor q (s.exceptional i.val) := by
    have sm : Smooth (s.structMap i.val ≫ₘ V.f ≫ₘ p) := s.smooth_structMapOver _ i.isLt.le
    have := s.center_smooth i.val i.isLt
    unfold q
    rw [BlowupSeq.structMap_succ, Category.assoc]
    exact isSmoothDivisor_exceptionalIdeal_nil (hasSNCWith_nil_of_smooth _ _)
      (s.isBlowup_blowupMap _ i.isLt)
  obtain ⟨U,_,c,j,hu,he⟩ := exists_chart_smoothDivisor_eq_coordIdeal_singleton q _ hd y hy
  obtain ⟨T,_,ht,le,ha,_⟩ := exists_etaleChart_subset q y U hu
  exact orderAt_eq_one_of_restrictIdeal_eq_coordIdeal_singleton q ha (c.restrict le) j _
    (restrictIdeal_coordIdeal_of_le le c _ _ he) y ht hy

open Classical in
/-- This holds on the entire smooth exceptional divisor, not just at its generic points. -/
theorem one_through (i : Fin s.length) (y : s.obj (i.val+1))
    (hy : y ∈ (s.exceptional i.val).support) :
    ((L.primes i).filter fun e => decide (y ∈ Set.range e.c.i)).length = 1 := by
  have h1 := exceptional_order V s i y hy
  refine one_factor _ (fun e : StepPrime V s hn i => e.sectionValue y) _ ?_ ?_ ?_
  · intro e
    exact decide_eq_true_iff.trans (e.support y).symm
  · rw [← L.product i y]
    exact (mem_support_iff_stalkIdeal_ne_top _ _).mp hy
  · rw [← L.product i y]
    exact ((orderAt_eq_one_iff _ _).mp h1).2
end

/-- A closed subscheme of an integral open piece containing its generic point
    must be the entire piece, as an ideal sheaf, not just on supports. -/
theorem equal_at_generic {X Y : Scheme.{0}} (I : X.IdealSheafData) [IsIntegral I.subscheme]
    (f : Y ⟶ X) [IsOpenImmersion f] (K : Y.IdealSheafData) (hle : I.comap f ≤ K)
    (x : Y) (hx : x ∈ K.support) (he : f x = I.subschemeι (genericPoint I.subscheme)) :
    K = I.comap f := by
  refine le_antisymm ?_ hle
  let a := pullback.fst f I.subschemeι
  let b := pullback.snd f I.subschemeι
  have hm : x ∈ Set.range a := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨_,he.symm⟩
  have : Nonempty ↥(pullback f I.subschemeι : Scheme.{0}) := ⟨hm.choose⟩
  have := isIntegral_of_isOpenImmersion b
  have ha : a (genericPoint _) = x := by
    apply f.injective
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
      genericPoint_eq_of_isOpenImmersion, he]
  have hk : a.ker = I.comap f := by
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, I.ker_subschemeι]
  rw [← hk, ← Scheme.Hom.ker_comp_of_isIso (𝟙 _) a, Scheme.Hom.ker_comp,
    Scheme.Hom.ker_eq_bot_of_isIso, Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff,
    ← Scheme.IdealSheafData.support_eq_top_iff, Scheme.IdealSheafData.support_comap]
  refine top_unique fun z _ => ?_
  exact ((genericPoint_specializes z).map a.continuous).mem_closed K.support.isClosed (ha.symm ▸ hx)

section
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (V : Source p) {I : V.Y.IdealSheafData} [IsIntegral I.subscheme]
    {E : List V.Y.IdealSheafData} (s : MarkedSeq (V.f ≫ₘ p) I E)

/-- Total transform containment suffices; no identification of the controlled
    transform with a strict transform is needed. -/
theorem center_near (i : Fin s.length) (x : s.obj i.val) (hx : Fresh s i.val x)
    (he : s.structMap i.val x = I.subschemeι (genericPoint I.subscheme))
    (hc : x ∈ (s.center i.val).support) :
    ∃ U : (s.obj i.val).Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ₘ s.structMap i.val) ∧
      (s.center i.val).comap U.ι = I.comap (U.ι ≫ₘ s.structMap i.val) := by
  obtain ⟨U,hu,ho⟩ := open_off_boundary s i.val i.isLt.le x hx
  refine ⟨U,hu,ho,equal_at_generic I _ _ ?_ ⟨x,hu⟩ ?_ he⟩
  · obtain ⟨D,hd,_⟩ := total_factor V s i.val i.isLt.le
    rw [Scheme.IdealSheafData.comap_comp, hd]
    exact Scheme.IdealSheafData.comap_mono U.ι
      ((Scheme.IdealSheafData.mul_le_left _ _).trans (s.ideal_vanishes _ i.isLt))
  · exact Scheme.IdealSheafData.mem_support_comap.mpr hc

theorem blowup_iso_near (hI : IsLocallyGeneratedByNonZeroDivisor I)
    (i : Fin s.length) (x : s.obj i.val) (hx : Fresh s i.val x)
    (he : s.structMap i.val x = I.subschemeι (genericPoint I.subscheme))
    (hc : x ∈ (s.center i.val).support) :
    ∃ U : (s.obj i.val).Opens, x ∈ U ∧ IsIso (s.blowupMap i.val ∣_ U) := by
  obtain ⟨U,hu,ho,eq⟩ := center_near V s i x hx he hc
  refine ⟨U,hu, ((s.isBlowup_blowupMap _ i.isLt).restrict U).isIso_of_isLocallyGeneratedByNonZeroDivisor ?_⟩
  rw [eq]
  exact hI.comap_of_isOpenImmersion _
end

theorem iso_preimage {X Y : Scheme.{0}} (g : Y ⟶ X) (U : X.Opens) [IsIso (g ∣_ U)]
    (x : X) (hx : x ∈ U) : ∃! y : Y, g y = x := by
  obtain ⟨y,hy⟩ := (g ∣_ U).surjective (⟨x,hx⟩ : U)
  rw [morphismRestrict_base] at hy
  refine ⟨y.val, congrArg Subtype.val hy, ?_⟩
  intro z hz
  let t : g ⁻¹ᵁ U := ⟨z,show g z ∈ U from hz.symm ▸ hx⟩
  have eq : t = y := by
    apply (g ∣_ U).injective
    rw [morphismRestrict_base,hy]
    exact Subtype.ext hz
  exact congrArg Subtype.val eq

variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {W Y : Source p} {g : Y.Y ⟶ W.Y}

theorem degree_at_iso (e : Prime Y) (U : W.Y.Opens)
    [IsIso (g ∣_ U)] (hu : (e.c.i ≫ₘ g) (genericPoint e.c.D.Y) ∈ U)
    (he : (e.c.i ≫ₘ g) ≫ₘ W.f = e.c.D.f) [IsProper (e.c.i ≫ₘ g)] :
    (overSource (W := W) (Y := e.c.D) (e.c.i ≫ₘ g) he).degree = 1 := by
  let z := genericPoint e.c.D.Y
  let j := (g ⁻¹ᵁ U).ι
  let y : g ⁻¹ᵁ U := ⟨e.c.i z,hu⟩
  have := e.c.closed
  have hj : IsOpenImmersion (j ≫ₘ g) := by
    unfold j
    rw [← morphismRestrict_ι]
    infer_instance
  apply Source.degree_eq_of_birational
  · exact (height_closed e.c.i z).trans ((Low.height_open (Y.f ≫ₘ p) j y).trans
      (Low.height_open (W.f ≫ₘ p) (j ≫ₘ g) y).symm)
  · have h₁ : IsIso ((j ≫ₘ g).residueFieldMap y) := inferInstance
    have h₂ : IsIso (g.residueFieldMap (e.c.i z)) :=
      IsIso.of_isIso_fac_right (Scheme.residueFieldMap_comp j g y).symm
    change Function.Bijective ((e.c.i ≫ₘ g).residueFieldMap z).hom
    rw [Scheme.residueFieldMap_comp]
    have hi : Function.Bijective (e.c.i.residueFieldMap z).hom := by
      refine ⟨(e.c.i.residueFieldMap z).hom.injective, ?_⟩
      intro b
      obtain ⟨u,rfl⟩ := e.c.D.Y.residue_surjective z b
      obtain ⟨v,rfl⟩ := e.c.i.stalkMap_surjective _ u
      exact ⟨Y.Y.residue _ v, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.residue_residueFieldMap e.c.i z)) v⟩
    exact hi.comp (ConcreteCategory.bijective_of_isIso (g.residueFieldMap (e.c.i z)))

variable [CharZero k] {J : W.Y.IdealSheafData}

/-- Rebase the dichotomy to W. A projective bundle over the original P could
    still occur; a positive-dimensional bundle over W has degree zero there. -/
theorem over_at_iso (hg : g ≫ₘ W.f = Y.f) (hb : IsBlowupAlongIdealSheaf g J)
    [Smooth (J.subschemeι ≫ₘ W.f ≫ₘ p)] (e : Prime Y)
    {T : Set (exceptionalIdeal g J).subscheme}
    (ht : T ∈ irreducibleComponents (exceptionalIdeal g J).subscheme)
    (he : Set.range e.c.i = (exceptionalIdeal g J).subschemeι '' T)
    (U : W.Y.Opens) [IsIso (g ∣_ U)] (hu : (e.c.i ≫ₘ g) (genericPoint e.c.D.Y) ∈ U) :
    OverDivisor (W := W) g J e := by
  have := LocallyOfFiniteType.isLocallyNoetherian (W.f ≫ₘ p)
  have := isProper_of_isBlowupAlongIdealSheaf hb
  have := e.c.closed
  let W₀ := overSource (W := W) (Y := W) (𝟙 _) (Category.id_comp W.f)
  let Y₀ := overSource (W := W) (Y := Y) g hg
  have hD : (e.c.i ≫ₘ g) ≫ₘ W.f = e.c.D.f := by rw [Category.assoc, hg, e.c.overBase]
  let D₀ := overSource (W := W) (Y := e.c.D) (e.c.i ≫ₘ g) hD
  let e₀ : Prime Y₀ := ⟨⟨D₀,e.c.i,e.c.closed,rfl,e.c.codim⟩,
    e.chart,e.mem,e.eqn,e.outside,e.inside⟩
  have sm : Smooth (J.subschemeι ≫ₘ W₀.f ≫ₘ W.f ≫ₘ p) := by
    change Smooth (J.subschemeι ≫ₘ 𝟙 _ ≫ₘ W.f ≫ₘ p)
    rw [Category.id_comp]
    infer_instance
  rcases exceptional_cases (W := W₀) (Y := Y₀) (Category.comp_id g) hb e₀ ht he with h|h
  · exact h
  · have h0 : D₀.degree = 0 := h.degree
    have h1 : D₀.degree = 1 := degree_at_iso (W := W) (Y := Y) e U hu hD
    omega

#print axioms one_through
#print axioms center_near
#print axioms blowup_iso_near
#print axioms iso_preimage
#print axioms over_at_iso
end H4.LM.Corrected.Pencil.Deformation
