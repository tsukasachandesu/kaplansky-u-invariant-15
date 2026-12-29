import H4DeformMultiplicity

/-! # Split the unique birational term from the old boundary terms -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open H4.LM.Truncated Desingularization.Blowup H4.LM H4.LM.LogModel H4.Stacks433 H4.Work.T06 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

theorem affine_ideal_eq {X : Scheme.{0}} (U : X.affineOpens) (A B : Ideal Γ(X,U.1))
    (h : ∀ (z : X) (hz : z ∈ U.1), Ideal.map (X.presheaf.germ U.1 z hz).hom A =
      Ideal.map (X.presheaf.germ U.1 z hz).hom B) : A = B := by
  apply Ideal.eq_of_localization_maximal
  intro P hp
  let p : PrimeSpectrum Γ(X,U.1) := ⟨P,hp.isPrime⟩
  have hU : IsAffineOpen U.1 := U.2
  let z := hU.fromSpec p
  have hz : z ∈ U.1 := by
    change z ∈ (U.1 : Set X)
    rw [← hU.range_fromSpec]
    exact ⟨p,rfl⟩
  have eq : hU.primeIdealOf ⟨z,hz⟩ = p := hU.fromSpec.injective (hU.fromSpec_primeIdealOf _)
  let f := (X.presheaf.germ U.1 z hz).hom
  let := f.toAlgebra
  have hh : IsLocalization P.primeCompl (X.presheaf.stalk z) := by
    have H := hU.isLocalization_stalk ⟨z,hz⟩
    rw [eq] at H
    exact H
  let e := IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk z) (Localization.AtPrime P)
  let g := e.toRingEquiv.toRingHom
  have comp : g.comp f = algebraMap _ (Localization.AtPrime P) := RingHom.ext e.commutes
  have H := congrArg (Ideal.map g) (h z hz)
  rw [Ideal.map_map, Ideal.map_map, comp] at H
  exact H

/-- The section hypotheses of `residual_difference` already imply Cartierness. -/
theorem cartier_section {X : Scheme.{0}} [IsIntegral X] (I : X.IdealSheafData)
    (hn : NonzeroOnComponents I) (a : Line X) {u : ∀ z : X, LocalRing z}
    (hu : a.IsSection u) (he : ∀ z, stalkIdeal I z = Ideal.span {u z}) :
    IsLocallyGeneratedByNonZeroDivisor I := by
  intro x
  obtain ⟨U,hx,b,hb⟩ := hu x
  obtain ⟨_,⟨V,ha,rfl⟩,hv,hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  have le : V ≤ U := hle
  let T : X.affineOpens := ⟨V,ha⟩
  let f : Γ(X,V) := X.presheaf.map (homOfLE le).op b
  have eq : I.ideal T = Ideal.span {f} := by
    apply affine_ideal_eq
    intro z hz
    rw [← stalkIdeal_eq_map_germ, he, Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {(X.presheaf.germ V z hz) (X.presheaf.map (homOfLE le).op b)}
    rw [X.presheaf.germ_res_apply, hb z (le hz)]
    exact (Ideal.span_singleton_mul_right_unit ((a.frame x z)⁻¹).isUnit (u z)).symm
  refine ⟨T,f,hv,?_,eq⟩
  have : Nonempty V := ⟨⟨x,hv⟩⟩
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h
  apply stalkIdeal_ne_bot_of_nonzeroOnComponents I hn x
  rw [stalkIdeal_eq_map_germ I x T hv, eq,h,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.map_bot]

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (V : Source p) {I : V.Y.IdealSheafData} [IsIntegral I.subscheme]
    {E : List V.Y.IdealSheafData} (s : MarkedSeq (V.f ≫ₘ p) I E)
    (hn : NonzeroOnComponents I) (L : PrimeLists V s hn)

open Classical in
noncomputable def freshPrimes (i : Fin s.length) : List (StepPrime V s hn i) :=
  (residual V s hn L i).filter fun e => decide (Fresh s i.val
    ((e.c.i ≫ₘ s.blowupMap i.val) (genericPoint e.c.D.Y)))

open Classical in
theorem fresh_eq_through (i : Fin s.length) (x : s.obj i.val) (hx : Fresh s i.val x)
    (he : s.structMap i.val x = I.subschemeι (genericPoint I.subscheme))
    (U : (s.obj i.val).Opens) (hu : x ∈ U) [IsIso (s.blowupMap i.val ∣_ U)]
    (y : s.obj (i.val+1)) (hy : s.blowupMap i.val y = x) :
    freshPrimes V s hn L i = (L.primes i).filter fun e => decide (y ∈ Set.range e.c.i) := by
  have := isNoetherian_of_locallyOfFiniteType (V.f ≫ₘ p)
  unfold freshPrimes residual
  rw [List.filter_filter]
  apply List.filter_congr
  intro e hm
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hf,hs⟩
    have hm' : e ∈ residual V s hn L i := List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩
    obtain ⟨r,hr,hη,_⟩ := (residual_birational V s hn L i e hm').resolve_left
      (fun ⟨D,hD,h⟩ => hf D hD h)
    refine ⟨genericPoint e.c.D.Y,(iso_preimage (s.blowupMap i.val) U x hu).unique ?_ hy⟩
    apply (before_encounter s _ i.isLt.le x hx).1
    change ((e.c.i ≫ₘ s.blowupMap i.val) ≫ₘ s.structMap i.val) (genericPoint e.c.D.Y) = _
    rw [← hr,Scheme.Hom.comp_apply,hη,he]
  · rintro ⟨z,rfl⟩
    have sp := (genericPoint_specializes z).map (e.c.i ≫ₘ s.blowupMap i.val).continuous
    change _ ⤳ s.blowupMap i.val (e.c.i z) at sp
    rw [hy] at sp
    refine ⟨fun D hD h => hx D hD (sp.mem_closed D.support.isClosed h), ?_⟩
    let W := level V s hn i.val i.isLt.le
    let Y := level V s hn (i.val+1) i.isLt
    have hg : s.blowupMap i.val ≫ₘ W.f = Y.f := by
      change s.blowupMap i.val ≫ₘ s.structMap i.val ≫ₘ V.f = s.structMap (i.val+1) ≫ₘ V.f
      rw [BlowupSeq.structMap_succ,Category.assoc]
    have sm : Smooth ((s.center i.val).subschemeι ≫ₘ W.f ≫ₘ p) := by
      change Smooth ((s.center i.val).subschemeι ≫ₘ (s.structMap i.val ≫ₘ V.f) ≫ₘ p)
      rw [Category.assoc (s.structMap i.val)]
      exact s.center_smooth i.val i.isLt
    obtain ⟨T,ht,hr⟩ := L.component i e hm
    exact over_at_iso (W := W) (Y := Y) hg (s.isBlowup_blowupMap _ i.isLt) e ht hr U
      (sp.mem_open U.isOpen hu)

open Classical in
/-- Multiplicity one at the first encounter, counting actual list entries. -/
theorem fresh_length (hI : IsLocallyGeneratedByNonZeroDivisor I) (i : Fin s.length)
    (hi : Encounter s (I.subschemeι (genericPoint I.subscheme)) i) :
    ((residual V s hn L i).filter fun e => decide (Fresh s i.val
      ((e.c.i ≫ₘ s.blowupMap i.val) (genericPoint e.c.D.Y)))).length = 1 := by
  obtain ⟨x,hx,he,hc⟩ := hi
  obtain ⟨U,hu,hiso⟩ := blowup_iso_near V s hI i x hx he hc
  obtain ⟨y,hy,_⟩ := iso_preimage (s.blowupMap i.val) U x hu
  change (freshPrimes V s hn L i).length = 1
  rw [fresh_eq_through V s hn L i x hx he U hu y hy]
  apply one_through
  rw [s.exceptional_eq, Scheme.IdealSheafData.mem_support_comap, hy]
  exact hc

open Classical in
noncomputable def oldPrimes (i : Fin s.length) : List (StepPrime V s hn i) :=
  (residual V s hn L i).filter fun e => decide (¬ Fresh s i.val
    ((e.c.i ≫ₘ s.blowupMap i.val) (genericPoint e.c.D.Y)))

variable (t : MarkedSeq (V.f ≫ₘ p) I []) (K : PrimeLists V t hn)

theorem split_residual (hI : IsLocallyGeneratedByNonZeroDivisor I) (done : t.finalIdeal = ⊤) :
    ∃ (i : Fin t.length) (e : StepPrime V t hn i),
      freshPrimes V t hn K i = [e] ∧
      (∃ r : e.c.D.Y ⟶ I.subscheme,
        r ≫ₘ I.subschemeι = (e.c.i ≫ₘ t.blowupMap i.val) ≫ₘ t.structMap i.val ∧
        r (genericPoint e.c.D.Y) = genericPoint I.subscheme ∧
        Function.Bijective (r.residueFieldMap (genericPoint e.c.D.Y)).hom) ∧
      ∀ {A : Type} [AddCommMonoid A] (f : Source p → A),
        (∑ j : Fin t.length, ((residual V t hn K j).map fun a => f a.c.D).sum) =
          f e.c.D + ∑ j : Fin t.length, ((oldPrimes V t hn K j).map fun a => f a.c.D).sum := by
  classical
  obtain ⟨i,hi,H⟩ := residual_stage V t hn K done
  obtain ⟨e,he⟩ := List.length_eq_one_iff.mp (fresh_length V t hn K hI i hi)
  change freshPrimes V t hn K i = [e] at he
  refine ⟨i,e,he,?_,?_⟩
  · have hm : e ∈ freshPrimes V t hn K i := he.symm ▸ List.mem_singleton_self _
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hm
    exact ((H i e hm).resolve_left fun ⟨D,hD,h⟩ => of_decide_eq_true hf D hD h).2
  · intro A inst f
    have eq (j : Fin t.length) : ((residual V t hn K j).map fun a => f a.c.D).sum =
        ((freshPrimes V t hn K j).map fun a => f a.c.D).sum +
          ((oldPrimes V t hn K j).map fun a => f a.c.D).sum :=
      (List.sum_map_filter_add_sum_map_filter_not
        (fun a : StepPrime V t hn j => Fresh t j.val
          ((a.c.i ≫ₘ t.blowupMap j.val) (genericPoint a.c.D.Y)))
        (fun a => f a.c.D) (residual V t hn K j)).symm
    simp_rw [eq]
    rw [Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp [he]
    · intro j _ hj
      have hz : freshPrimes V t hn K j = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha hf
        exact hj ((H j a ha).resolve_left fun ⟨D,hD,h⟩ => of_decide_eq_true hf D hD h).1
      simp [hz]
    · simp

variable [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]

/-- For an integral section divisor, isolate a single birational model.
    The remaining sum contains only contributions on the previous boundary. -/
theorem fresh_difference (a : Line V.Y) {u : ∀ z : V.Y, LocalRing z}
    (hu : a.IsSection u) (he : ∀ z, stalkIdeal I z = Ideal.span {u z}) :
    let s := kollarPrincipalization k V.Y (V.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
    let C := corrected (B.canonical p)
    let d := Corrected.codim V + 1
    ∃ (L : PrimeLists V s hn) (i : Fin s.length) (e : StepPrime V s hn i)
        (r : e.c.D.Y ⟶ I.subscheme) (γ : C.M (d+3)),
      freshPrimes V s hn L i = [e] ∧
      r ≫ₘ I.subschemeι = (e.c.i ≫ₘ s.blowupMap i.val) ≫ₘ s.structMap i.val ∧
      r (genericPoint e.c.D.Y) = genericPoint I.subscheme ∧
      Function.Bijective (r.residueFieldMap (genericPoint e.c.D.Y)).hom ∧
      integral A6.charts d ⟨V,[a]⟩ - (C.gen e.c.D +
        ∑ j : Fin s.length, ((oldPrimes V s hn L j).map fun b => C.gen b.c.D).sum) = C.v γ.val := by
  intro s C d
  obtain ⟨L,γ,hγ⟩ := residual_difference V hn a hu he
  have done : s.finalIdeal = ⊤ := isPrincAlg_kollarPrincipalization.final_eq_top
    k V.Y (V.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
  obtain ⟨i,e,hf,⟨r,hr,hη,hb⟩,eq⟩ := split_residual V hn s L (cartier_section I hn a hu he) done
  refine ⟨L,i,e,r,γ,hf,hr,hη,hb,?_⟩
  rw [← eq C.gen]
  exact hγ

#check @fresh_difference
#print axioms fresh_difference
#print axioms cartier_section
#print axioms fresh_length
#print axioms split_residual
end H4.LM.Corrected.Pencil.Deformation
