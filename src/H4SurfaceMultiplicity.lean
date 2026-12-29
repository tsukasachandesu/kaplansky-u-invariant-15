import H4SurfaceBridge

/-! # 極小素点で局所化した切断の重複度と H4 の colength -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.LogModel
namespace H4.Work.T04.Surface
open OAI.AlgebraicGeometry.Divisors.LineBundles
open SurfaceRationalOrderIntersection.BundleCycles
open LocalizedEquationLength.BundleCycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {X : Scheme.{0}} [IsIntegral X] {x y : X}

theorem branch_localization (h : x ⤳ y) :
    letI := (germ h).toAlgebra
    IsLocalization (vanishing h).primeCompl (LocalRing x) := by
  letI := (germ h).toAlgebra
  apply (isLocalization_iff _ _).mpr
  refine ⟨fun r => not_not.mp (show ¬ ¬ IsUnit (germ h r.val) from r.property),?_,?_⟩
  · intro u
    obtain ⟨U,hU,hy,_⟩ := exists_isAffineOpen_mem_and_subset (U:=⊤) (x:=y) trivial
    have hx := h.mem_open U.isOpen hy
    let p := hU.primeIdealOf ⟨x,hx⟩
    letI : Algebra Γ(X,U) (LocalRing x) := (X.presheaf.germ U x hx).hom.toAlgebra
    haveI := hU.isLocalization_stalk ⟨x,hx⟩
    obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj p.asIdeal.primeCompl u
    have hb : IsUnit (X.presheaf.germ U x hx b.val) :=
      IsLocalization.map_units (X.presheaf.stalk x) b
    have ne : X.presheaf.germ U y hy b.val ∉ vanishing h := by
      apply not_not.mpr
      rw [germ_of_section]; exact hb
    refine ⟨⟨X.presheaf.germ U y hy a,⟨X.presheaf.germ U y hy b.val,ne⟩⟩,?_⟩
    change u * germ h (X.presheaf.germ U y hy b.val) = germ h (X.presheaf.germ U y hy a)
    rw [germ_of_section,germ_of_section]
    exact eq
  · intro a b e
    have inj : Function.Injective (atGeneric y) :=
      IsFractionRing.injective (LocalRing y) X.functionField
    change germ h a = germ h b at e
    obtain rfl := inj ((generic_germ h a).symm.trans
      ((congrArg (atGeneric x) e).trans (generic_germ h b)))
    exact ⟨1,rfl⟩

theorem ord_transport {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (a : R) :
    Ring.ord R a = Ring.ord S (e a) := by
  let f := e.toRingHom
  have he : Ideal.comap f (Ideal.span {e a}) = Ideal.span {a} := by
    have hk : Ideal.comap f ⊥ = ⊥ := by
      ext t
      change e t = 0 ↔ t = 0
      exact map_eq_zero_iff _ e.injective
    rw [show Ideal.span {e a} = Ideal.map f (Ideal.span {a}) by
          rw [Ideal.map_span,Set.image_singleton]; rfl,
        Ideal.comap_map_of_surjective f e.surjective,hk,sup_bot_eq]
  rw [Ring.ord,Ring.ord,Module.length_quotient,Module.length_quotient,
    coheight_comap_surj f e.surjective,he]

theorem multiplicity (h : x ⤳ y) (b : LocalRing y) :
    primeEquationMultiplicity b (vanishing h) (vanishing_prime h) =
      (colength (genericPoint_specializes x) (germ h b)).toNat := by
  letI := (germ h).toAlgebra
  letI : IsLocalization (vanishing h).primeCompl (LocalRing x) := branch_localization h
  let e := IsLocalization.algEquiv (vanishing h).primeCompl
    (Localization (vanishing h).primeCompl) (LocalRing x)
  rw [primeEquationMultiplicity_eq_ord,colength,generic_zero,sup_eq_right.mpr bot_le,
    ord_transport e.toRingEquiv]
  change (Ring.ord (LocalRing x) (e (algebraMap _ _ b))).toNat = _
  rw [e.commutes,Ring.ord,Module.length_quotient]
  rfl

#print axioms multiplicity
end H4.Work.T04.Surface
end
