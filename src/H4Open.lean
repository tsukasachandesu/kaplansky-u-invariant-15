import H4Affine
import QuadricProjective
import MovingPatch

/-! Dehomogenization at a linear form. Only the later integrality argument
needs a nonsingular form and a distinguished coordinate. -/
noncomputable section
namespace Kap15.QuadricCycle.Chart
open MvPolynomial CategoryTheory AlgebraicGeometry HomogeneousLocalization

variable {F I : Type} [Field F] [Fintype I] (a l : I → F)

abbrev Patch := Away (pieces a) (lin a l)
abbrev Loc := Localization.Away (lin a l)

def dehom : Patch a l →+* RingOf a l :=
  (IsLocalization.Away.lift (S := Loc a l) (lin a l)
    (g := restrict a l) (by rw [restrict_lin]; exact isUnit_one)).comp
      (algebraMap (Patch a l) (Loc a l))

theorem dehom_mk (n : ℕ) (x : Cone a) (hx : x ∈ pieces a (n • (1 : ℕ))) :
    dehom a l (Away.mk _ (lin_one a l) n x hx) = restrict a l x := by
  let h : IsUnit (restrict a l (lin a l)) := (restrict_lin a l).symm ▸ isUnit_one
  let f := IsLocalization.Away.lift (S := Loc a l) (lin a l) h
  have hf (z) : f (algebraMap (Cone a) (Loc a l) z) = restrict a l z :=
    IsLocalization.Away.lift_eq _ _ _
  let d : Submonoid.powers (lin a l) := ⟨lin a l ^ n,n,rfl⟩
  have he := congrArg f (IsLocalization.mk'_spec (Loc a l) x d)
  rw [map_mul,hf,hf,show (d : Cone a) = lin a l ^ n from rfl,map_pow,restrict_lin,
    one_pow,mul_one] at he
  change f (Away.mk _ (lin_one a l) n x hx).val = _
  rw [Away.val_mk,Localization.mk_eq_mk']
  exact he

/-- Homogeneous polynomials vanishing on the affine slice vanish after
localization. The comparison is made before assuming the cone integral. -/
theorem localized_zero {n : ℕ} {p : MvPolynomial I F} (hp : p.IsHomogeneous n)
    (h : Ideal.Quotient.mk (defining a l) p = 0) :
    algebraMap (Cone a) (Loc a l) (Ideal.Quotient.mk (equationIdeal a) p) = 0 := by
  let j := (algebraMap (Cone a) (Loc a l)).comp (Ideal.Quotient.mk (equationIdeal a))
  let s := j.comp C
  let x (i : I) := j (X i)
  let t := j (slice l)
  have ht : (∑ i, s (l i) * x i) = t := by simp [t,s,x,slice]
  have hu : IsUnit t := IsLocalization.Away.algebraMap_isUnit (lin a l)
  have hq : (∑ i, s (a i) * (x i)^2) = 0 := by
    have hz : Ideal.Quotient.mk (equationIdeal a) (eqn a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have he : j (eqn a) = 0 := by rw [RingHom.comp_apply,hz,map_zero]
    simpa only [s,x,RingHom.comp_apply,eqn,map_sum,map_mul,map_pow] using he
  obtain ⟨r,hr,hs,_⟩ := chart_coordinates a l s x hq (ht.symm ▸ hu)
  let : Algebra F (Loc a l) := s.toAlgebra
  let y : I → Loc a l := fun i => r (coordinate a l i)
  have hxy : t • y = x := by
    funext i
    change t * r (coordinate a l i) = x i
    rw [mul_comm,← ht,hr]
  have hy : (aeval y : MvPolynomial I F →ₐ[F] Loc a l).toRingHom =
      r.comp (Ideal.Quotient.mk (defining a l)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (aeval_C y c).trans (DFunLike.congr_fun hs c).symm
    · intro i
      exact aeval_X y i
  have hx : (aeval x : MvPolynomial I F →ₐ[F] Loc a l).toRingHom = j := by
    apply MvPolynomial.ringHom_ext
    · intro c; exact aeval_C x c
    · intro i; exact aeval_X x i
  change j p = 0
  rw [← hx,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,← hxy,Moving.homogeneous_scale hp]
  have hz : aeval y p = 0 :=
    (DFunLike.congr_fun hy p).trans (by rw [RingHom.comp_apply,h,map_zero])
  rw [hz,mul_zero]

theorem dehom_bijective : Function.Bijective (dehom a l) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨n,x,hx,rfl⟩ := Away.mk_surjective _ (lin_one a l) z
    rw [dehom_mk] at hz
    obtain ⟨p,hp,rfl⟩ := hx
    have he := localized_zero a l (n := n • (1 : ℕ)) (p := p) hp hz
    apply HomogeneousLocalization.val_injective _
    change Localization.mk (Ideal.Quotient.mk (equationIdeal a) p)
      (⟨lin a l ^ n,n,rfl⟩ : Submonoid.powers (lin a l)) = _
    rw [Localization.mk_eq_mk',val_zero,IsLocalization.mk'_eq_iff_eq_mul,zero_mul]
    exact he
  · intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using MvPolynomial.induction_on with
    | C c =>
      let x := Ideal.Quotient.mk (equationIdeal a) (C c)
      have hx : x ∈ pieces a (0 • (1 : ℕ)) := ⟨C c, isHomogeneous_C _ _, rfl⟩
      exact ⟨_,dehom_mk a l 0 x hx⟩
    | add p q hp hq =>
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := hq
      exact ⟨u+v,by rw [map_add,hu,hv,map_add]⟩
    | mul_X p i hp =>
      obtain ⟨u,hu⟩ := hp
      let x := Ideal.Quotient.mk (equationIdeal a) (X i)
      have hx : x ∈ pieces a (1 • (1 : ℕ)) := ⟨X i, isHomogeneous_X _ _, rfl⟩
      refine ⟨u * Away.mk _ (lin_one a l) 1 x hx,?_⟩
      rw [map_mul,hu,dehom_mk,map_mul]
      rfl

def dehomEquiv : Patch a l ≃+* RingOf a l :=
  RingEquiv.ofBijective _ (dehom_bijective a l)

private theorem map_bijective {S : Type} [CommRing S] (e : RingOf a l ≃+* S)
    (f : Cone a →+* S) (hf : f = e.toRingHom.comp (restrict a l))
    (h : Submonoid.powers (lin a l) ≤ (Submonoid.powers (f (lin a l))).comap f) :
    Function.Bijective ((IsLocalization.map (S := Loc a l) (Localization.Away (f (lin a l))) f h).comp
      (algebraMap (Patch a l) (Loc a l))) := by
  let R := Localization.Away (f (lin a l))
  have hu : Submonoid.powers (f (lin a l)) ≤ IsUnit.submonoid S := by
    rintro _ ⟨n,rfl⟩
    have h1 : f (lin a l) = 1 := by rw [hf,RingHom.comp_apply,restrict_lin,map_one]
    exact (show IsUnit (f (lin a l)) by rw [h1]; exact isUnit_one).pow n
  have bij : Function.Bijective (algebraMap S R) := (IsLocalization.atUnits S _ hu).bijective
  let g := IsLocalization.Away.lift (S := Loc a l) (lin a l) (g := restrict a l)
    (by rw [restrict_lin]; exact isUnit_one)
  have eq : IsLocalization.map (S := Loc a l) R f h =
      (algebraMap S R).comp (e.toRingHom.comp g) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (lin a l))
    rw [IsLocalization.map_comp,RingHom.comp_assoc,RingHom.comp_assoc,
      show g.comp (algebraMap _ _) = restrict a l from IsLocalization.Away.lift_comp _ _,← hf]
  rw [eq]
  exact bij.comp (e.bijective.comp (dehom_bijective a l))

set_option backward.isDefEq.respectTransparency false in
theorem restriction_iso : IsIso (into_projective a l ∣_ Proj.basicOpen (pieces a) (lin a l)) := by
  unfold into_projective
  rw [Proj.fromOfGlobalSections_morphismRestrict _ _ _ Nat.zero_lt_one (lin_one a l)]
  apply +allowSynthFailures IsIso.comp_isIso
  unfold Proj.toBasicOpenOfGlobalSections
  have : IsAffine (affine a l) := by unfold affine; infer_instance
  let e := (Scheme.ΓSpecIso (CommRingCat.of (RingOf a l))).symm.commRingCatIsoToRingEquiv
  have iso (h : Submonoid.powers (lin a l) ≤
      (Submonoid.powers (sectionHom a l (lin a l))).comap (sectionHom a l)) :
      IsIso (CommRingCat.ofHom
        ((IsLocalization.map (S := Loc a l) (Localization.Away (sectionHom a l (lin a l)))
          (sectionHom a l) h).comp (algebraMap (Patch a l) (Loc a l)))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (map_bijective a l e (sectionHom a l) rfl h)
  have h : Submonoid.powers (lin a l) ≤
      (Submonoid.powers (sectionHom a l (lin a l))).comap (sectionHom a l) := by
    rw [← Submonoid.map_le_iff_le_comap,Submonoid.map_powers]
  have := iso h
  infer_instance

/-- Any normalized linear section is the corresponding standard open. -/
def sliceIso : affine a l ≅ (Proj.basicOpen (pieces a) (lin a l)).toScheme :=
  letI := restriction_iso a l
  (affine a l).topIso.symm ≪≫ ((affine a l).isoOfEq (lands_in_chart a l).symm) ≪≫
    asIso (into_projective a l ∣_ Proj.basicOpen (pieces a) (lin a l))

theorem sliceIso_ι :
    CategoryStruct.comp (sliceIso a l).hom (Proj.basicOpen (pieces a) (lin a l)).ι =
      into_projective a l := by
  simp only [sliceIso,Iso.trans_hom,Iso.symm_hom,asIso_hom,Category.assoc,
    morphismRestrict_ι,Scheme.isoOfEq_hom_ι_assoc,← Scheme.topIso_hom,Iso.inv_hom_id_assoc]

#print axioms sliceIso_ι

end Kap15.QuadricCycle.Chart
end
