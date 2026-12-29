import H4LogUnit
import H4LowDegrees
import ResolutionCharZero.Coordinates.ClopenPiece

/-!
# 滑らかな Cartier 因子の成分を H4 の Prime にする

閉埋め込みの茎の核をアフィン開上の方程式で計算し、主イデアル定理で
次元差が 1 であることを示す。空の因子も許す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace H4.Generic.Cycles Hironaka
namespace H4.LM.IAS
open LogModel
set_option backward.isDefEq.respectTransparency false
variable {T X : Scheme.{0}} {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

theorem ker_germ [IsIntegral T] (i : T ⟶ X) [IsClosedImmersion i]
    (z : T) (U : X.affineOpens) (h : i z ∈ U.1) :
    RingHom.ker (i.stalkMap z).hom =
      Ideal.map (X.presheaf.germ U.1 _ h).hom (i.ker.ideal U) := by
  let : Algebra Γ(X,U.1) (LocalRing (i z)) := (X.presheaf.germ U.1 _ h).hom.toAlgebra
  let y : U.1 := ⟨i z,h⟩
  have := U.2.isLocalization_stalk y
  let J := RingHom.ker (i.stalkMap z).hom
  have eq : i.ker.ideal U = J.under Γ(X,U.1) := by
    rw [i.ker_apply]
    ext a
    change (i.app U.1).hom a = 0 ↔
      (i.stalkMap z).hom (X.presheaf.germ U.1 _ h a) = 0
    rw [i.germ_stalkMap_apply]
    exact (map_eq_zero_iff _ (germ_injective_of_isIntegral T z
      (show z ∈ i ⁻¹ᵁ U.1 from h))).symm
  rw [eq]
  exact (IsLocalization.map_under (U.2.primeIdealOf y).asIdeal.primeCompl
    (LocalRing (i z)) J).symm

private theorem charts [IsIntegral T] (i : T ⟶ X) [IsClosedImmersion i]
    (hc : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor i.ker) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a : Γ(X,U)),
      (∀ (z : X) (hz : z ∈ U), z ∉ Set.range i → IsUnit (X.presheaf.germ U z hz a)) ∧
      ∀ (t : T) (ht : i t ∈ U),
        RingHom.ker (i.stalkMap t).hom = Ideal.span {X.presheaf.germ U (i t) ht a} := by
  obtain ⟨U,a,hx,_,ha⟩ := hc x
  refine ⟨U.1,hx,a,?_,?_⟩
  · intro z hz hn
    have e : z ∉ i.ker.support := by
      change z ∉ (i.ker.support : Set X)
      rw [Scheme.Hom.support_ker,i.isClosedMap.isClosed_range.closure_eq]
      exact hn
    have g := not_ne_iff.mp (mt (mem_support_iff_stalkIdeal_ne_top i.ker z).mpr e)
    rw [stalkIdeal_eq_map_germ _ _ U hz,ha,Ideal.map_span,Set.image_singleton] at g
    exact Ideal.span_singleton_eq_top.mp g
  · intro t ht
    rw [ker_germ i t U ht,ha,Ideal.map_span,Set.image_singleton]

variable {W : Source p}

private theorem dimension_diff [IsIntegral T] (i : T ⟶ W.Y) [IsClosedImmersion i]
    (hc : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor i.ker) :
    (Order.height (genericPoint T)).toNat + 1 = W.dim := by
  have := source_noetherian p W
  let t := genericPoint T
  have ne : i t ≠ genericPoint W.Y := by
    intro h
    apply effectiveCartierNoComponent _ _ hc Set.univ
      (by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
    intro z _
    have hη : genericPoint W.Y ∈ i.ker.support := h ▸ i.range_subset_ker_support (Set.mem_range_self t)
    exact (genericPoint_specializes z).mem_closed i.ker.support.isClosed hη
  have le : 1 ≤ Order.coheight (i t) := by
    have lt : i t < genericPoint W.Y :=
      ⟨genericPoint_specializes _,fun h =>
        ne (Specializes.antisymm h (genericPoint_specializes _)).eq⟩
    exact le_trans (le_add_self) (Order.coheight_add_one_le lt)
  have e : RingHom.ker (i.stalkMap t).hom = IsLocalRing.maximalIdeal (LocalRing (i t)) :=
    IsLocalRing.ker_eq_maximalIdeal (K := T.functionField) _ (i.stalkMap_surjective t)
  obtain ⟨U,hu,a,_,ha⟩ := charts i hc (i t)
  let M := IsLocalRing.maximalIdeal (LocalRing (i t))
  have : M.IsPrincipal := ⟨_,e.symm.trans (ha t hu)⟩
  have lm := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes M M
    ⟨⟨inferInstance,le_rfl⟩,fun _ h _ => h.2⟩
  have eq : Order.coheight (i t) = 1 := by
    apply le_antisymm _ le
    apply WithBot.coe_le_coe.mp
    rw [← ringKrullDim_stalk_eq_coheight,← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.mpr lm
  have g := Low.height_add (W.f ≫ p) (i t)
  rw [eq,← height_closed] at g
  have fin : Order.height t ≠ ⊤ := by
    intro h
    exact W.finiteDim (by rw [← g,h,top_add])
  unfold Source.dim
  rw [← g,ENat.toNat_add fin (by simp)]
  rfl

theorem one_piece (D : W.Y.IdealSheafData) (hd : IsSmoothDivisor (W.f ≫ p) D)
    (C : Set D.subscheme) (h : C ∈ irreducibleComponents D.subscheme) :
    ∃ d : Prime W, Set.range d.c.i = D.subschemeι '' C ∧
      ∀ t : d.c.D.Y, RingHom.ker (d.c.i.stalkMap t).hom = stalkIdeal D (d.c.i t) := by
  have hcl := isClopen_irreducibleComponent_of_smooth _ hd.2 h
  let U : D.subscheme.Opens := ⟨C,hcl.isOpen⟩
  let i := U.ι ≫ D.subschemeι
  have : IsClosedImmersion U.ι :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [U.range_ι]; exact hcl.isClosed)
  have : IsClosedImmersion i := by unfold i; infer_instance
  have := hd.2
  have sm : Smooth (i ≫ W.f ≫ p) := by unfold i; rw [Category.assoc]; infer_instance
  have : IrreducibleSpace U.toScheme := Subtype.irreducibleSpace h.1
  have := Hironaka.isReduced_of_smooth (i ≫ W.f ≫ p)
  have := isIntegral_of_irreducibleSpace_of_isReduced U.toScheme
  let S : Source p := {
    Y := U.toScheme
    f := i ≫ W.f
    smooth := by rw [Category.assoc]; exact sm
    compact := by rw [Category.assoc]; infer_instance
    qp := by
      obtain ⟨n,j,hj,e⟩ := W.qp
      exact ⟨n,i ≫ j,inferInstance,by simp only [Category.assoc,e]⟩ }
  have hc : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor i.ker :=
    isEffectiveCartier_pieceIdeal D U hcl.isClosed hd.1
  let c : Component p W := ⟨S,i,inferInstance,rfl,dimension_diff i hc⟩
  choose chart mem f spec using charts i hc
  refine ⟨⟨c,chart,mem,f,fun x => (spec x).1,fun x => (spec x).2⟩,?_,?_⟩
  · change Set.range (D.subschemeι ∘ U.ι) = _
    rw [Set.range_comp,U.range_ι]
    rfl
  · intro t
    change RingHom.ker (i.stalkMap t).hom = stalkIdeal D (i t)
    obtain ⟨N,htN,hle⟩ := exists_opens_preimage_le D U (i t) ⟨U.ι t,t.2,rfl⟩
    let y : ↥N := ⟨i t,htN⟩
    have eq := congrArg (fun I => stalkIdeal I y)
      (restrictIdeal_pieceIdeal_of_preimage_le D U hcl.isClosed N hle)
    rw [restrictIdeal_eq,restrictIdeal_eq,stalkIdeal_comap,stalkIdeal_comap] at eq
    have bij : Function.Bijective (N.ι.stalkMap y).hom :=
      (asIso (N.ι.stalkMap y)).commRingCatIsoToRingEquiv.bijective
    apply_fun Ideal.comap (N.ι.stalkMap y).hom at eq
    rw [Ideal.comap_map_of_bijective _ bij,Ideal.comap_map_of_bijective _ bij] at eq
    obtain ⟨V,hV,hv,_⟩ := Opens.isBasis_iff_nbhd.mp W.Y.isBasis_affineOpens
      (show i t ∈ (⊤ : W.Y.Opens) from trivial)
    rw [ker_germ i t ⟨V,hV⟩ hv]
    change stalkIdeal i.ker (i t) = stalkIdeal D (i t) at eq
    rw [stalkIdeal_eq_map_germ i.ker _ ⟨V,hV⟩ hv] at eq
    exact eq

/-- 各境界因子の台は、有限個の滑らかな素因子の台の和集合。 -/
theorem prime_cover (D : W.Y.IdealSheafData) (hd : IsSmoothDivisor (W.f ≫ p) D) :
    ∃ ds : List (Prime W), ∀ y : W.Y, y ∈ D.support ↔ ∃ d ∈ ds, y ∈ Set.range d.c.i := by
  classical
  have := source_noetherian p W
  have := isNoetherian_of_locallyOfFiniteType D.subschemeι
  let F := irreducibleComponents D.subscheme
  let := (NoetherianSpace.finite_irreducibleComponents (α := ↥D.subscheme)).fintype
  choose f hf _ using fun c : F => one_piece D hd c.val c.property
  refine ⟨Finset.univ.toList.map f,fun y => ?_⟩
  change y ∈ (D.support : Set W.Y) ↔ _
  rw [← show Set.range D.subschemeι = (D.support : Set W.Y) from
    Scheme.IdealSheafData.range_subschemeι D]
  constructor
  · rintro ⟨z,rfl⟩
    let c : F := ⟨irreducibleComponent z,irreducibleComponent_mem_irreducibleComponents z⟩
    refine ⟨f c,List.mem_map.mpr ⟨c,by simp,rfl⟩,?_⟩
    rw [hf]
    exact ⟨z,mem_irreducibleComponent,rfl⟩
  · rintro ⟨d,hd,h⟩
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
    rw [hf] at h
    exact Set.image_subset_range _ _ h

theorem resolve_primes [CharZero k] (r : Resolution p)
    (x : P) (u : (LocalRing x)ˣ) :
    ∃ (Y : Source p) (e : Y.image = x), birational Y ∧
      ∃ ds : List (Prime Y), ∀ y : Y.Y, (∀ d ∈ ds, y ∉ Set.range d.c.i) →
        ∃ v : (LocalRing y)ˣ, atGenericUnit y v = pullFunction Y (e.symm ▸ u) := by
  obtain ⟨Y,e,b,E,snc,h⟩ := resolve_unit r x u
  have cover (L : List Y.Y.IdealSheafData) (hl : ∀ D ∈ L, IsSmoothDivisor (Y.f ≫ p) D) :
      ∃ ds : List (Prime Y), ∀ y : Y.Y, (∀ d ∈ ds, y ∉ Set.range d.c.i) →
        ∀ D ∈ L, y ∉ D.support := by
    induction L with
    | nil => exact ⟨[],by simp⟩
    | cons D L ih =>
      obtain ⟨a,ha⟩ := prime_cover D (hl D (by simp))
      obtain ⟨b,hb⟩ := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))
      refine ⟨a ++ b,fun y hy d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · intro hz
        obtain ⟨c,hc,hz⟩ := (ha y).mp hz
        exact hy c (List.mem_append.mpr (.inl hc)) hz
      · exact hb y (fun c hc => hy c (List.mem_append.mpr (.inr hc))) d hd
  obtain ⟨ds,hds⟩ := cover E snc.1
  exact ⟨Y,e,b,ds,fun y hy => h y (hds y hy)⟩

#check @resolve_primes
#print axioms resolve_primes

end H4.LM.IAS
end
