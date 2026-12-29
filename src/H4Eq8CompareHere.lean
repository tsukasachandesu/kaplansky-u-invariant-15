import H4Eq8TwoSections

/-! # From a chartwise comparison to the value of the given smooth divisor -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}

open H4.LM.LogModel Desingularization.Blowup H4.Work.T06

def CompareHere (I J K : X.IdealSheafData) (x : Spec (.of L) ⟶ X) (r : L) (z : X) : Prop :=
  ∃ (U : X.affineOpens) (_ : z ∈ U.1) (h : ⊤ ≤ x ⁻¹ᵁ U.1) (f g a : Γ(X,U.1)),
    I.ideal U = Ideal.span {f} ∧ J.ideal U = Ideal.span {g} ∧ K.ideal U = Ideal.span {a} ∧
    f ≠ 0 ∧ g ≠ 0 ∧ atPoint x _ h f = r * atPoint x _ h (a * g ^ 2)

theorem CompareHere.push {I J K : X.IdealSheafData} (j : Y ⟶ X) [IsOpenImmersion j]
    (u : Spec (.of L) ⟶ Y) (x : Spec (.of L) ⟶ X) (ex : u ≫ₘ j = x) {r : L} {y : Y}
    (h : CompareHere (I.comap j) (J.comap j) (K.comap j) u r y) : CompareHere I J K x r (j y) := by
  subst x
  obtain ⟨U,hU,hu,f,g,a,ef,eg,ea,nf,ng,e⟩ := h
  let V : X.affineOpens := ⟨j ''ᵁ U.1,U.2.image_of_isOpenImmersion j⟩
  let φ := (j.appIso U.1).inv.hom
  have span (A : X.IdealSheafData) (c : Γ(Y,U.1))
      (hc : (A.comap j).ideal U = Ideal.span {c}) : A.ideal V = Ideal.span {φ c} := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hc
    rw [← Ideal.map_comap_of_surjective φ (j.appIso U.1).symm.commRingCatIsoToRingEquiv.surjective
      (A.ideal V)]
    change Ideal.map φ (Ideal.comap φ (A.ideal V)) = _
    rw [show Ideal.comap φ (A.ideal V) = _ from hc,Ideal.map_span,Set.image_singleton]
  have sub : U.1 ≤ j ⁻¹ᵁ V.1 := (j.preimage_image_eq U.1).ge
  have hp : ⊤ ≤ (u ≫ₘ j) ⁻¹ᵁ V.1 := fun _ ht => sub (hu ht)
  have ev (c : Γ(Y,U.1)) : atPoint (u ≫ₘ j) V.1 hp (φ c) = atPoint u _ hu c := by
    have t := atPoint_comp u j sub hu (φ c)
    have he : (j.appIso U.1).inv ≫ₘ j.appLE V.1 U.1 sub = 𝟙 _ := by
      rw [Scheme.Hom.appIso_inv_appLE]; simp
    exact t.symm.trans (congrArg (atPoint u _ hu) (congr($(he).hom c)))
  refine ⟨V,sub hU,hp,φ f,φ g,φ a,span I f ef,span J g eg,span K a ea,?_,?_,?_⟩
  · exact fun he => nf ((j.appIso U.1).symm.commRingCatIsoToRingEquiv.injective (he.trans (map_zero φ).symm))
  · exact fun he => ng ((j.appIso U.1).symm.commRingCatIsoToRingEquiv.injective (he.trans (map_zero φ).symm))
  · rw [← map_pow,← map_mul,ev,ev,e]

variable {p : P ⟶ Spec (.of k)} {A V B : Source p}

open H4.LM.LogModel (Prime)

theorem prime_value [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (d : ℤ) (i : A.Y ⟶ V.Y) [IsClosedImmersion i] (e : i ≫ₘ V.f = A.f)
    (hc : IsLocallyGeneratedByNonZeroDivisor i.ker) :
    ∃ a : LogModel.Prime V, a.c.i.ker = i.ker ∧ bareValue d A = bareValue d a.c.D := by
  have ei : i.ker.subschemeι.ker = i.ker := i.ker.ker_subschemeι
  have := IsClosedImmersion.isIso_lift i.ker.subschemeι i ei
  let u := IsClosedImmersion.lift i.ker.subschemeι i ei.le
  have eu : u ≫ₘ i.ker.subschemeι = i := IsClosedImmersion.lift_fac ..
  have := Function.Surjective.irreducibleSpace u.continuous u.surjective
  have sm : Smooth (i.ker.subschemeι ≫ₘ V.f ≫ₘ p) := by
    rw [← show inv u ≫ₘ i = i.ker.subschemeι by rw [← cancel_epi u,IsIso.hom_inv_id_assoc,eu],
      Category.assoc,← Category.assoc i,e]
    infer_instance
  obtain ⟨a,ha⟩ := prime_of_irreducible (M := V) i.ker ⟨hc,sm⟩
  have := a.c.closed
  have := IsClosedImmersion.isIso_lift a.c.i i ha
  let l := IsClosedImmersion.lift a.c.i i ha.le
  have hl : l ≫ₘ a.c.i = i := IsClosedImmersion.lift_fac ..
  refine ⟨a,ha,value_chain d (.rel _ _ (.iso ⟨asIso l,?_,.nil⟩))⟩
  change l ≫ₘ a.c.D.f = A.f
  rw [← a.c.overBase,← Category.assoc,hl,e]

theorem compare_value [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (d : ℤ) (π : V.Y ⟶ B.Y) (e : π ≫ₘ B.f = V.f) (H : Line V.Y)
    (charts : Fiber.Charts (B.f ≫ₘ p) π (frames H) 1)
    (i : A.Y ⟶ V.Y) [IsClosedImmersion i] (ei : i ≫ₘ V.f = A.f)
    (σ τ : B.Y ⟶ V.Y) [IsClosedImmersion τ] (et : τ ≫ₘ π = 𝟙 _)
    (x : Spec (.of L) ⟶ V.Y) (hx : ∀ t, x t = genericPoint V.Y) (r : L)
    (h : ∀ z, CompareHere i.ker τ.ker ((i.ker.comap σ).comap π) x r z) :
    bareValue d A = (2 : ℤ) • bareValue d B := by
  have hi : IsLocallyGeneratedByNonZeroDivisor i.ker := by
    intro z
    obtain ⟨U,hz,_,f,_,_,ef,_,_,nf,_⟩ := h z
    have : Nonempty U.1 := ⟨⟨z,hz⟩⟩
    exact ⟨U,f,hz,mem_nonZeroDivisors_of_ne_zero nf,ef⟩
  have ht : IsLocallyGeneratedByNonZeroDivisor τ.ker := by
    intro z
    obtain ⟨U,hz,_,_,g,_,_,eg,_,_,ng,_⟩ := h z
    have : Nonempty U.1 := ⟨⟨z,hz⟩⟩
    exact ⟨U,g,hz,mem_nonZeroDivisors_of_ne_zero ng,eg⟩
  obtain ⟨a,ha,va⟩ := prime_value (A := A) (V := V) d i ei hi
  obtain ⟨b,hb,vb⟩ := prime_value (A := B) (V := V) d τ
    (by rw [← e,← Category.assoc,et,Category.id_comp]) ht
  rw [va,vb,show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,natCast_zsmul]
  refine two_sections_value d π e H charts σ a b 2 x hx r ?_
  intro z
  obtain ⟨U,hz,hp,f,g,c,ef,eg,ec,_,_,eq⟩ := h z
  refine ⟨U.1,hz,hp,f,c * g^2,?_,?_,eq⟩
  · rw [ha,stalkIdeal_eq_map_germ _ z U hz,ef,Ideal.map_span,Set.image_singleton]
  · rw [ha,hb,stalkIdeal_eq_map_germ _ z U hz,stalkIdeal_eq_map_germ τ.ker z U hz,ec,eg,
      Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton,
      Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,map_mul,map_pow]

#print axioms CompareHere.push
#print axioms prime_value
#print axioms compare_value
end H4.LM.Corrected.Pencil.Diagonal
end
