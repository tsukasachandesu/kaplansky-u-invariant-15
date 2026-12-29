import TensorLineParity
import WeakFive
import FlagLine

/-! A step in the tower under the comparison with a general line. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F E K R : Type} [Field F] [CharZero F] [Field E] [Field K] [Field R]
    [Algebra F K] [Algebra F E] [Algebra E R] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [IsScalarTower F E R]
    {X : Submodule F K} {D : Submodule E R} {d n k : ℕ}

set_option maxHeartbeats 1700000 in
theorem LineFormula.step {a : Fin n → F} (h : LineFormula X D d)
    (hf : GrowthParity (k+1) a) (he : WeakParity (k+1) (fun i => algebraMap F E (a i)))
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (hx : Lead (d+1) (growth X) 2)
    (hD : D.FG) : GrowthParity k (fun i => algebraMap F K (a i)) := by
  intro T _ _ w hw hq U hu hd
  let : Algebra F T := Algebra.compHom T (algebraMap F K)
  let : IsScalarTower F K T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨A,hA,rfl⟩ := lift_space F hu
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  change w j ≠ 0 at hj
  let x := fun i => (w j)⁻¹ * w i
  have h1x : 1 ≤ space F x := Submodule.one_le.mpr (subset_span ⟨j,inv_mul_cancel₀ hj⟩)
  have hx' : (∑ i,algebraMap F T (a i) * x i ^ 2) = 0 := by
    change Subform.Q (fun i => algebraMap F T (a i)) (fun i => (w j)⁻¹ * w i) = 0
    rw [Subform.Qmul,show Subform.Q (fun i => algebraMap F T (a i)) w = 0 from hq,mul_zero]
  have hdim : sectionDim (space K x) (extend K A) = sectionDim (space K w) (extend K A) :=
    funext fun i => congrArg Int.ofNat (line_scale_rank (inv_ne_zero hj) w _ i)
  rw [←hdim,←extend_space (F := F)] at hd ⊢
  exact h.parity hf he hX h1 hg hx hD x h1x hA hx' hd

theorem step_hom {R' : Type} [Field R'] [Algebra F R'] [Algebra E R']
    [IsScalarTower F E R'] {D' : Submodule E R'} {a : Fin n → F}
    (φ : K →ₐ[F] R') (h : letI : Algebra K R' := φ.toRingHom.toAlgebra; LineFormula X D' d)
    (hf : GrowthParity (k+1) a) (he : WeakParity (k+1) (fun i => algebraMap F E (a i)))
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (hx : Lead (d+1) (growth X) 2)
    (hD : D'.FG) : GrowthParity k (fun i => algebraMap F K (a i)) := by
  let : Algebra K R' := φ.toRingHom.toAlgebra
  have : IsScalarTower F K R' := IsScalarTower.of_algebraMap_eq fun i => (φ.commutes i).symm
  exact LineFormula.step h hf he hX h1 hg hx hD

variable {a : Fin 15 → F} {b : Fin 16 → F}
    [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)]

def PlaneLineRule (b : Fin 16 → F) [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)] : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] (x y : Fin 15 → E) (σ : E →ₐ[F] E)
      (φ : Quad b →ₐ[F] RatFunc E),
    Line.OnLine b x y → Line.Mirrors σ.toRingHom x → Line.Mirrors σ.toRingHom y →
    Line.Tracks x y φ →
    letI : Algebra (Quad b) (RatFunc E) := φ.toRingHom.toAlgebra
    letI : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m := 13) b + 0*t) :=
      inferInstanceAs (Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t))
    LineFormula (K := Quad b) (space F (standard (m := 13) b)) (span E {1,(RatFunc.X : RatFunc E)}) 13

set_option maxHeartbeats 2200000 in
theorem flag_descent (line : PlaneLineRule b) (hk : k+1 ≤ 5)
    (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a) (hb : Aniso b)
    (hf : GrowthParity (k+1) a) : GrowthParity k (fun i => algebraMap F (Quad b) (a i)) := by
  obtain ⟨L,iL,kL,fL,tower,path,x,y,σ,φ,hxy,hσx,hσy,hφ,_⟩ := Line.generic_flag hb
  have hb' := anisotropic_coeff_ne_zero b hb
  have : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m := 13) b + 0*t) :=
    inferInstanceAs (Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t))
  have hp : ChartPath F L (algebraMap F L) [16,14] := by
    rw [IsScalarTower.algebraMap_eq F (Quad b) L]
    exact ChartPath.cons (m := 13) b hb' path
  have he := (weak_flag_five_rat ha hi hp).lower hk
  have hc := line _ x y σ φ hxy hσx hσy hφ
  exact step_hom (K := Quad b) φ (X := space F (standard (m := 13) b))
    (D' := span (RatFunc L) {1,(RatFunc.X : RatFunc (RatFunc L))}) (d := 13) hc hf he (space_fg _) (space_one (standard_last (m := 13) b))
    (standard_generates (m := 13) (a := b)) (standard_lead (m := 13) hb')
    (fg_span ((Set.finite_singleton _).insert _))

#print axioms flag_descent
end Kap15.Hilbert
end
