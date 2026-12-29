import QuadPlace
import PlaneTransfer
import MatrixOnly

/-!
# Consequences before a first failure of divisibility by four

Every extension that makes the sixteen-form isotropic must also
violate divisibility by four. Over a quadratic extension, divisibility by
two persists and a plane must appear at degree two modulo four.
-/

namespace Kap15
open Module
variable {F E K : Type} [Field F] [Field E] [Field K]
    {a : Fin 15 → F} {b : Fin 16 → F}

theorem PlaneDiv.quad [CharZero F] [Algebra F E]
    (hb : Aniso b) [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)]
    (he : ¬ Aniso (fun i => algebraMap F E (b i))) {d : ℕ}
    (h : PlaneDiv d (fun i => algebraMap F E (a i))) :
    PlaneDiv d (fun i => algebraMap F (Quad b) (a i)) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : Fact (∀ r : ChartFrac F 13, r^2 ≠ radicand (m := 13) b + 0*r) := inferInstanceAs
    (Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r))
  exact PlaneDiv.specializes (a := a) (Place.quad_place (m := 13) hb he) h

theorem PlaneDiv.over_degree_two [Algebra F E] [FiniteDimensional F E]
    (hd : finrank F E = 2) (h : PlaneDiv 4 a) :
    PlaneDiv 2 (fun i => algebraMap F E (a i)) := by
  intro M _ _ _ x y li hx hy hxy
  let : Algebra F M := ((algebraMap E M).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional F M := Module.Finite.trans E M
  have hm := h M x y li hx hy hxy
  rw [← finrank_mul_finrank F E M,hd] at hm
  omega

theorem PlaneDiv.two_not_four (h2 : PlaneDiv 2 a) (h4 : ¬ PlaneDiv 4 a) :
    HasTwoPlane a := by
  unfold PlaneDiv at h4
  push Not at h4
  obtain ⟨M,_,_,_,x,y,li,hx,hy,hxy,hn⟩ := h4
  have h := h2 M x y li hx hy hxy
  exact ⟨M,inferInstance,inferInstance,inferInstance,by omega,x,y,li,hx,hy,hxy⟩

def ForcesPlane (a : Fin 15 → F) (b : Fin 16 → F) : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E], ¬ Aniso (fun i => algebraMap F E (b i)) →
    ¬ PlaneDiv 4 (fun i => algebraMap F E (a i))

theorem HasTwoPlane.forces [CharZero F] (hb : Aniso b)
    [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)]
    (h : HasTwoPlane (fun i => algebraMap F (Quad b) (a i))) :
    ForcesPlane a b := by
  intro E _ _ he h4
  exact (PlaneDiv.quad (a := a) hb he h4).excludes h

theorem ForcesPlane.quadratic [Algebra F E] [FiniteDimensional F E]
    (h : ForcesPlane a b) (ha : PlaneDiv 4 a) (hd : finrank F E = 2)
    (he : ¬ Aniso (fun i => algebraMap F E (b i))) :
    HasTwoPlane (fun i => algebraMap F E (a i)) :=
  (ha.over_degree_two hd).two_not_four (h E he)

theorem FirstLoss.forces_plane (h : FirstLoss) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (f : K₀ →+* F) (b : Fin 16 → F),
      Reached F f ∧ MatrixCase (coeff f) ∧ Aniso (coeff f) ∧ Aniso b ∧
      PlaneDiv 4 (coeff f) ∧ ForcesPlane (coeff f) b := by
  obtain ⟨F,_,_,f,b,_,hr,hm,ha,hn,hb,_,_,hp,_⟩ := h.matrix_plane
  exact ⟨F,inferInstance,inferInstance,f,b,hr,hm,ha,hb,
    PlaneDiv.four ha hn,HasTwoPlane.forces (a := coeff f) hb hp⟩

end Kap15
