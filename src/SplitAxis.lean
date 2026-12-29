import GeometricCone

/-! Cutting the affine cone of a hyperbolic plane and a residual quadratic form. -/
noncomputable section
namespace Kap15.Moving.Cone
open QuadraticMap
variable {F A σ : Type} [Field F] [CommRing A] [Algebra F A]
    [Fintype σ] [DecidableEq σ] {a : σ → F}

structure Axis (a : σ → F) (l r : A) (z : σ → A) : Prop where
  equation : l*r + diagonal a A z = 0
  lift : ∀ {T : Type} [CommRing T] [Algebra F T] (u v : T) (w : σ → T),
    u*v + diagonal a T w = 0 → ∃ f : A →ₐ[F] T, f l = u ∧ f r = v ∧ f ∘ z = w
  unique : ∀ {T : Type} [CommRing T] [Algebra F T] (f g : A →ₐ[F] T),
    f l = g l → f r = g r → f ∘ z = g ∘ z → f = g

namespace Axis
variable {l r : A} {z : σ → A} (H : Axis a l r z)
include H

theorem nonzero : l ≠ 0 := by
  obtain ⟨f,hf,_⟩ := H.lift (1:F) 0 0 (by simp)
  intro h
  exact one_ne_zero (by rw [←hf,h,map_zero] : (1:F) = 0)

theorem prime [CharZero F] (hn : 3 ≤ Fintype.card σ) (ha : ∀ i, a i ≠ 0) :
    Prime l := by
  let D := RingOf (quad a)
  haveI : IsDomain D := domain_of_nonzero hn ha
  let C := IsScalarTower.toAlgHom F D (Polynomial D)
  have hw : diagonal a (Polynomial D) (C ∘ root a) = 0 := by
    rw [←diagonal_map,(root_universal a).null,map_zero]
  obtain ⟨f,hfl,hfr,hfz⟩ := H.lift 0 Polynomial.X (C ∘ root a) (by rw [zero_mul,hw,add_zero])
  let I : Ideal A := Ideal.span {l}
  let j := Ideal.Quotient.mkₐ F I
  have hl : j l = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hj : diagonal a (A ⧸ I) (j ∘ z) = 0 := by
    have he := congrArg j H.equation
    rwa [map_add,map_mul,hl,zero_mul,zero_add,diagonal_map,map_zero] at he
  obtain ⟨g,hg⟩ := (root_universal a).represent (j ∘ z) hj
  let k := Polynomial.aevalTower g (j r)
  have hjk : k.comp f = j := by
    refine H.unique _ _ ?_ ?_ ?_
    · rw [AlgHom.comp_apply,hfl,map_zero,hl]
    · rw [AlgHom.comp_apply,hfr]
      exact Polynomial.aevalTower_X _ _
    · funext i
      change k ((f ∘ z) i) = _
      rw [hfz]
      change k (Polynomial.C (root a i)) = _
      exact (Polynomial.aevalTower_C _ _ _).trans (congrFun hg i)
  have eq (v : A) (hv : f v = 0) : l ∣ v := by
    have he : j v = 0 := by rw [←hjk,AlgHom.comp_apply,hv,map_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  refine ⟨H.nonzero,?_,?_⟩
  · intro hu
    exact (hu.map f).ne_zero hfl
  intro u v huv
  have he : f (u*v) = 0 := by obtain ⟨c,hc⟩ := huv; rw [hc,map_mul,hfl,zero_mul]
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).imp (eq _) (eq _)

#print axioms prime
end Axis
end Kap15.Moving.Cone
end
