import H4TowerHomogeneous
import H4TowerRational

/-! # 切片の座標環を一つの平方根の付加で表す -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open Polynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]

def rootEquiv {S : Type} [CommRing S] (d : S) :
    AdjoinRoot (X ^ 2 - C d) ≃ₐ[S] QuadraticAlgebra S d 0 := by
  let f := X ^ 2 - C d
  let D := QuadraticAlgebra S d 0
  let t : D := QuadraticAlgebra.omega
  let z := AdjoinRoot.root f
  have ht : eval₂ (algebraMap S D) t f = 0 := by
    simp only [f,eval₂_sub,eval₂_mul,eval₂_X,eval₂_C,pow_two]
    unfold t D
    rw [QuadraticAlgebra.omega_mul_omega_eq_add,zero_smul,add_zero,Algebra.smul_def,
      mul_one,sub_self]
  have hz : z * z = d • (1 : AdjoinRoot f) + (0 : S) • z := by
    have h : AdjoinRoot.mk f (X^2 - C d) = 0 := AdjoinRoot.mk_self
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero,pow_two] at h
    rw [zero_smul,add_zero,Algebra.smul_def,mul_one,AdjoinRoot.algebraMap_eq]
    exact h
  let u := AdjoinRoot.liftAlgHom f (Algebra.ofId S D) t ht
  let v := QuadraticAlgebra.lift (⟨z,hz⟩ : {a : AdjoinRoot f // a*a = d • 1 + (0:S) • a})
  have hu : u z = t := AdjoinRoot.liftAlgHom_root ..
  have hv : v t = z := congrArg Subtype.val
    (QuadraticAlgebra.lift.symm_apply_apply (⟨z,hz⟩ : {a : AdjoinRoot f // a*a = d • 1 + (0:S) • a}))
  refine AlgEquiv.ofAlgHom u v (QuadraticAlgebra.algHom_ext ?_) (AdjoinRoot.algHom_ext ?_)
  · change u (v t) = t
    rw [hv,hu]
  · change v (u z) = z
    rw [hu,hv]

variable (c : K) (b : Fin 5 → K)

abbrev scale (b : Fin 5 → K) : K := -(b 0)⁻¹
abbrev rest (b : Fin 5 → K) : Fin 4 → K := fun i => scale b * b i.succ
def equation (c : K) (b : Fin 5 → K) : P K :=
  diag (Fin.cons (α:=fun _ => K) (scale b * c) (rest b))

theorem dehom_equation : dehom (equation c b) =
    MvPolynomial.C (scale b) *
      (MvPolynomial.C c + ∑ i : Fin 4, MvPolynomial.C (b i.succ) * MvPolynomial.X i ^ 2) := by
  rw [equation,diag,Fin.sum_univ_succ]
  simp only [rest,Fin.cons_zero,Fin.cons_succ,map_add,map_mul,map_pow,dehom_zero,
    dehom_succ,dehom_C,map_sum,one_pow,mul_one,mul_add,Finset.mul_sum,mul_assoc]

theorem split_equation (hb : b 0 ≠ 0) : MvPolynomial.finSuccEquiv K 4 (quad c b) =
    C (MvPolynomial.C (b 0)) * (X^2 - C (dehom (equation c b))) := by
  have const (a : K) : MvPolynomial.finSuccEquiv K 4 (MvPolynomial.C a) =
      C (MvPolynomial.C a) := (MvPolynomial.finSuccEquiv K 4).commutes a
  have unit_eq : C (MvPolynomial.C (b 0)) * C (MvPolynomial.C (scale b)) =
      (-1 : (B K)[X]) := by
    rw [←map_mul,←map_mul,scale,mul_neg,mul_inv_cancel₀ hb,map_neg,map_one,map_neg,map_one]
  rw [quad,Fin.sum_univ_succ,dehom_equation,mul_sub,map_mul C,←mul_assoc,unit_eq]
  simp only [map_add,map_mul,map_sum,map_pow,const,MvPolynomial.finSuccEquiv_X_zero,
    MvPolynomial.finSuccEquiv_X_succ]
  ring

def modelEquiv (hb : b 0 ≠ 0) : Model c b ≃+* R (equation c b) := by
  let d := dehom (equation c b)
  refine RingEquiv.trans (Ideal.quotientEquiv (Ideal.span {quad c b})
    (Ideal.span {X^2 - C d}) (MvPolynomial.finSuccEquiv K 4).toRingEquiv ?_)
    (rootEquiv d).toRingEquiv
  rw [Ideal.map_span,Set.image_singleton]
  change Ideal.span {X^2 - C d} = Ideal.span {MvPolynomial.finSuccEquiv K 4 (quad c b)}
  rw [split_equation c b hb,Ideal.span_singleton_mul_left_unit
    (((isUnit_iff_ne_zero.mpr hb).map MvPolynomial.C).map C)]

#print axioms rootEquiv
#print axioms modelEquiv
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
