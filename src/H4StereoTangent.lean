import H4StereoPoint

/-! The tangent hyperplane quotient is the affine cone of the residual form. -/
noncomputable section
open MvPolynomial
namespace Kap15.H4Coordinates.Cuts.Pencil.Stereo
set_option maxHeartbeats 490000
set_option backward.isDefEq.respectTransparency false
variable {F R : Type} [Field F] [CommRing R] [Algebra F R] {n : ℕ}
  (r : F) (b : Fin n → F)

abbrev tangent := Ideal.span ({t r b} : Set (Sphere r b))

theorem tangent_relation (p : Sphere r b →ₐ[F] R) (hp : p (t r b) = 0) :
    aeval (p ∘ y r b) (quad 0 b) = 0 := by
  have e := congrArg p (relation r b)
  simpa [eqnAt,quad,hp] using e

def fromCone (p : Sphere r b →ₐ[F] R) (hp : p (t r b) = 0) : Model 0 b →ₐ[F] R := by
  refine Ideal.Quotient.liftₐ _ (aeval (p ∘ y r b)) ?_
  change Ideal.span {quad 0 b} ≤ RingHom.ker (aeval (R := F) (p ∘ y r b))
  rw [Ideal.span_le,Set.singleton_subset_iff]
  exact tangent_relation r b p hp

theorem fromCone_X (p : Sphere r b →ₐ[F] R) (hp : p (t r b) = 0) (i : Fin n) :
    fromCone r b p hp (Ideal.Quotient.mk _ (X i)) = p (y r b i) :=
  aeval_X (R := F) (p ∘ y r b) i

private def identify (p : Sphere r b →ₐ[F] R) (hp : p (t r b) = 0)
    (hs : Function.Surjective p)
    (f : R →ₐ[F] Model 0 b)
    (hy : ∀ i, f (p (y r b i)) = Ideal.Quotient.mk _ (X i)) : R ≃ₐ[F] Model 0 b := by
  let g := fromCone r b p hp
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change f (fromCone r b p hp (Ideal.Quotient.mk _ (X i))) = _
    rw [fromCone_X]
    exact hy i
  · have h : (g.comp f).comp p = p := by
      apply ext r b
      · simp only [AlgHom.comp_apply,hp,map_zero]
      · intro i
        simp only [AlgHom.comp_apply,hy,g,fromCone_X]
    exact AlgHom.ext (fun x => by
      obtain ⟨a,rfl⟩ := hs x
      exact DFunLike.congr_fun h a)


def tangentEquiv : (Sphere r b ⧸ tangent r b) ≃ₐ[F] Model 0 b := by
  let A := Sphere r b ⧸ tangent r b
  let p := Ideal.Quotient.mkₐ F (tangent r b)
  let q := Ideal.Quotient.mkₐ F (Ideal.span {quad 0 b})
  let v : Fin n → Model 0 b := fun i => q (X i)
  have hp : p (t r b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hq : q (quad 0 b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hv : eqnAt r b 0 v = 0 := by
    rw [map_quad] at hq
    simpa [eqnAt,v] using hq
  let f := Ideal.Quotient.liftₐ (tangent r b) (point r b 0 v hv) (by
    change tangent r b ≤ RingHom.ker (point r b 0 v hv)
    rw [tangent,Ideal.span_le,Set.singleton_subset_iff]
    exact point_t _ _ _ _ _)
  refine identify (R := A) r b p hp Ideal.Quotient.mk_surjective f ?_
  intro i
  exact point_y r b 0 v hv i

#print axioms tangentEquiv
end Kap15.H4Coordinates.Cuts.Pencil.Stereo
end
