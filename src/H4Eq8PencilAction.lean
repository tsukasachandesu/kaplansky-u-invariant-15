import H4Eq8Resolution
import H4Eq8AmbientRow
import H4Eq8Principal
import H4DeformCentre

/-! # Equivariant resolution of the actual deformation blowup with arbitrary centre -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.Stacks433 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} (V : Source p)
    (J : V.Y.IdealSheafData)

theorem pencil_action (τ : projectiveSpace k 1 ⟶ projectiveSpace k 1) [IsIso τ]
    (hk : τ ≫ₘ projectiveMap k 1 = projectiveMap k 1) (hz : zeroPoint ≫ₘ τ = zeroPoint) :
    ∃ σ : total V ⟶ total V, IsIso σ ∧ σ ≫ₘ down V = down V ∧
      σ ≫ₘ param V = param V ≫ₘ τ ∧ (centreIdeal V J).comap σ = centreIdeal V J := by
  have hi : inv τ ≫ₘ projectiveMap k 1 = projectiveMap k 1 := by rw [IsIso.inv_comp_eq, hk]
  let σ : total V ⟶ total V := pullback.lift (down V) (param V ≫ₘ τ)
    (by rw [Category.assoc, hk]; exact pullback.condition)
  let r : total V ⟶ total V := pullback.lift (down V) (param V ≫ₘ inv τ)
    (by rw [Category.assoc, hi]; exact pullback.condition)
  have sd : σ ≫ₘ down V = down V := pullback.lift_fst ..
  have sp : σ ≫ₘ param V = param V ≫ₘ τ := pullback.lift_snd ..
  have rd : r ≫ₘ down V = down V := pullback.lift_fst ..
  have rp : r ≫ₘ param V = param V ≫ₘ inv τ := pullback.lift_snd ..
  have sr : σ ≫ₘ r = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, rd, sd, Category.id_comp]
    · rw [Category.assoc, rp, ← Category.assoc, sp, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id, Category.id_comp]
  have rs : r ≫ₘ σ = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, sd, rd, Category.id_comp]
    · rw [Category.assoc, sp, ← Category.assoc, rp, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]
  refine ⟨σ, ⟨⟨r,sr,rs⟩⟩, sd, sp, ?_⟩
  have he : zeroSection V ≫ₘ σ = zeroSection V := by
    apply pullback.hom_ext
    · rw [Category.assoc, sd]
    · rw [Category.assoc, sp, ← Category.assoc, zeroSection_param, Category.assoc, hz]
  have he' : zeroSection V ≫ₘ r = zeroSection V := by
    calc
      _ = (zeroSection V ≫ₘ σ) ≫ₘ r := by rw [he]
      _ = _ := by rw [Category.assoc, sr, Category.comp_id]
  have le (g : total V ⟶ total V) (hg : zeroSection V ≫ₘ g = zeroSection V) :
      (centreIdeal V J).comap g ≤ centreIdeal V J := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, centreIdeal, Scheme.IdealSheafData.map_ker,
      centreι, Category.assoc, hg]
  refine le_antisymm (le _ he) ?_
  have h : ((centreIdeal V J).comap r).comap σ ≤ (centreIdeal V J).comap σ :=
    Scheme.IdealSheafData.comap_mono σ (le _ he')
  rwa [← Scheme.IdealSheafData.comap_comp, sr, Scheme.IdealSheafData.comap_id] at h

/-- The two support conditions of `principal_motion` hold on any integral model above
this pencil that carries its generic point to the generic point of the product. -/
theorem pencil_support (off : genericPoint V.Y ∉ J.support) {W : Scheme.{0}} [IsIntegral W]
    (f : W ⟶ total V) (h : f (genericPoint W) = genericPoint (total V)) :
    let I := (centreIdeal V J).comap f
    let z := zeroPoint (k := k) (IsLocalRing.closedPoint k)
    NonzeroOnComponents I ∧ (∀ y ∈ I.support, (f ≫ₘ down V) y ≠ (f ≫ₘ down V) (genericPoint W)) ∧
      (∀ y ∈ I.support, (f ≫ₘ param V) y = z) ∧ (f ≫ₘ param V) (genericPoint W) ⤳ z := by
  intro I z
  have base : down V (genericPoint (total V)) = genericPoint V.Y := by
    apply (Specializes.antisymm _ (genericPoint_specializes _)).eq
    have sp := (genericPoint_specializes (zeroSection V (genericPoint V.Y))).map (down V).continuous
    rw [← Scheme.Hom.comp_apply, zeroSection_down] at sp
    exact sp
  have zero (x : V.Y) : param V (zeroSection V x) = z := by
    rw [← Scheme.Hom.comp_apply, zeroSection_param, Scheme.Hom.comp_apply]
    exact congrArg zeroPoint (Subsingleton.elim _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nonzeroOnComponents_iff, irreducibleComponents_eq_singleton]
    rintro _ (rfl : _ = Set.univ) all
    have hy := Scheme.IdealSheafData.mem_support_comap.mp (all (Set.mem_univ (genericPoint W)))
    rw [h] at hy
    exact (zeroPrime V).generic_away (centre_support_le V J hy)
  · intro y hy eq
    have hle : J.comap (down V) ≤ centreIdeal V J := by rw [centreIdeal_eq_sup]; exact le_sup_right
    have hm := Scheme.IdealSheafData.support_antitone hle (Scheme.IdealSheafData.mem_support_comap.mp hy)
    have m : (f ≫ₘ down V) y ∈ J.support := by
      rw [Scheme.Hom.comp_apply]; exact Scheme.IdealSheafData.mem_support_comap.mp hm
    rw [eq, Scheme.Hom.comp_apply, h, base] at m
    exact off m
  · intro y hy
    obtain ⟨x,hx⟩ := centre_support_le V J (Scheme.IdealSheafData.mem_support_comap.mp hy)
    rw [Scheme.Hom.comp_apply, ← hx, zero]
  · rw [Scheme.Hom.comp_apply, h, ← zero (genericPoint V.Y)]
    exact (genericPoint_specializes _).map (param V).continuous

variable [CharZero k] [LocallyOfFiniteType p] [QuasiCompact p]

/-- No regularity or reducedness of `J` is used. The potentially singular intermediate
scheme and the actual blowup map are retained for the strict-transform calculation. -/
theorem resolved_pencil (τ : projectiveSpace k 1 ⟶ projectiveSpace k 1) [IsIso τ]
    (hk : τ ≫ₘ projectiveMap k 1 = projectiveMap k 1) (hz : zeroPoint ≫ₘ τ = zeroPoint) :
    ∃ (X : Scheme.{0}) (π : X ⟶ total V) (W : Source p) (u : W.Y ⟶ X) (σ : W.Y ⟶ W.Y),
      IsBlowupAlongIdealSheaf π (centreIdeal V J) ∧ IsIntegral X ∧ IsProper u ∧
      ∃ _ : IsProper π, IsIso (u ∣_ ((π ≫ₘ (ambient V).f) ≫ₘ p).smoothLocus) ∧
      let f := u ≫ₘ π
      f ≫ₘ (ambient V).f = W.f ∧ f (genericPoint W.Y) = genericPoint (total V) ∧
      IsIso σ ∧ σ ≫ₘ W.f = W.f ∧ ((centreIdeal V J).comap f).comap σ = (centreIdeal V J).comap f ∧
      σ ≫ₘ f ≫ₘ down V = f ≫ₘ down V ∧ σ ≫ₘ f ≫ₘ param V = (f ≫ₘ param V) ≫ₘ τ ∧
      (Diagonal.Acts 2 Diagonal.lineWeight (projectiveMap k 1) τ (𝟙 _) →
        Diagonal.Embedded 2 (W.f ≫ₘ p) σ) := by
  obtain ⟨s, si, sd, sp, sc⟩ := pencil_action V J τ hk hz
  obtain ⟨X, π, hb⟩ := exists_isBlowupAlongIdealSheaf (total V) (centreIdeal V J)
  have := isNoetherian_of_locallyOfFiniteType ((ambient V).f ≫ₘ p)
  have small : ((centreIdeal V J).support : Set (total V)) ≠ Set.univ := fun h =>
    (zeroPrime V).generic_away (centre_support_le V J (h.symm ▸ Set.mem_univ _))
  obtain ⟨ix,U,hd,_,hi⟩ := isIntegral_and_exists_dense_isIso_restrict _ _ _ _ hb small
  have pr := isProper_of_isBlowupAlongIdealSheaf hb
  obtain ⟨b, bi, be, _⟩ := invariant_blowup hb s sc
  have br : b ≫ₘ π ≫ₘ (ambient V).f = π ≫ₘ (ambient V).f := by
    change b ≫ₘ π ≫ₘ down V ≫ₘ V.f = π ≫ₘ down V ≫ₘ V.f
    rw [← Category.assoc, be, Category.assoc, ← Category.assoc s, sd]
  have qp : QuasiProjective ((π ≫ₘ (ambient V).f) ≫ₘ p) := by
    rw [Category.assoc]; exact blowupPreservesQP k _ π _ hb (ambient V).qp
  obtain ⟨W, u, σ, wo, pu, iso, si', eq, se, _, lift⟩ := resolution_source p (π ≫ₘ (ambient V).f) b br qp
  let f := u ≫ₘ π
  have fe : σ ≫ₘ f = f ≫ₘ s := by
    unfold f
    rw [← Category.assoc, eq, Category.assoc, be, Category.assoc]
  refine ⟨X, π, W, u, σ, hb, ix, pu, pr, iso, ?_, ?_, si', se, ?_, ?_, ?_, ?_⟩
  · exact (Category.assoc ..).trans wo
  · obtain ⟨x,hx⟩ := hd.nonempty
    have top := (genericPoint_specializes x).mem_open U.isOpen hx
    obtain ⟨a,ha⟩ := (iso_preimage π U _ top).exists
    have gen : π (genericPoint X) = genericPoint (total V) := by
      apply (Specializes.antisymm _ (genericPoint_specializes _)).eq
      exact ha ▸ (genericPoint_specializes a).map π.continuous
    let q := (π ≫ₘ (ambient V).f) ≫ₘ p
    obtain ⟨y,hy⟩ := (iso_preimage u q.smoothLocus _ q.genericPoint_mem_smoothLocus_of_perfectField).exists
    apply (Specializes.antisymm _ (genericPoint_specializes _)).eq
    have e : f y = genericPoint (total V) := by rw [show f = u ≫ₘ π from rfl, Scheme.Hom.comp_apply, hy, gen]
    exact e ▸ (genericPoint_specializes y).map f.continuous
  · rw [← Scheme.IdealSheafData.comap_comp, fe, Scheme.IdealSheafData.comap_comp, sc]
  · rw [← Category.assoc, fe, Category.assoc, sd]
  · rw [← Category.assoc, fe, Category.assoc, sp, Category.assoc f]
  · intro ht
    apply lift
    rw [Category.assoc]
    have emb := Diagonal.ambient_embedding V sd sp ht
    have sk : s ≫ₘ (ambient V).f ≫ₘ p = (ambient V).f ≫ₘ p := by
      change s ≫ₘ (down V ≫ₘ V.f) ≫ₘ p = (down V ≫ₘ V.f) ≫ₘ p
      rw [Category.assoc, ← Category.assoc s, sd]
    exact emb.blowup (by norm_num) Parity.powers_two sk be hb sc
      (fun h => (zeroPrime V).generic_away (centre_support_le V J h))

#print axioms pencil_action
#print axioms pencil_support
#print axioms resolved_pencil

end H4.LM.Corrected.Pencil.Deformation
end
