import PrimeLayers

/-! Realizing a cyclic prime quotient by coordinates in a field. -/
noncomputable section
namespace Kap15.Hilbert
open Submodule Module Kap15.Hilbert.Graded
open scoped Pointwise

variable {F T : Type} [Field F] [Field T] [Algebra F T]
    {V : Submodule F T} {I : ℕ → Submodule F T}
    {t : T}

theorem PrimeLayers.affine_map (h : PrimeLayers V I) (ht : t ∈ V) (hne : t ∉ I 1) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E)
      (p : homogeneousChart V ht →ₐ[F] E), ∀ a, p a = 0 ↔ a.val ∈ fractionsOf I t := by
  let S := homogeneousChart V ht
  let J : Ideal S := h.affineIdeal ht
  haveI : J.IsPrime := h.affine_prime ht hne
  let E := FractionRing (S ⧸ J)
  let i := IsScalarTower.toAlgHom F (S ⧸ J) E
  let p := i.comp (Ideal.Quotient.mkₐ F J)
  refine ⟨E,inferInstance,inferInstance,p,fun a => ?_⟩
  have hi : Function.Injective i := IsFractionRing.injective _ _
  rw [AlgHom.comp_apply,map_eq_zero_iff _ hi,Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  rfl

theorem scaled_chart (ht : t ∈ V) (ht0 : t ≠ 0)
    {W : Submodule F (homogeneousChart V ht)}
    (hw : W.map (homogeneousChart V ht).val.toLinearMap = (F ∙ t⁻¹) * V)
    (n : ℕ) :
    ∃ f : homogeneousChart V ht →ₗ[F] T, Function.Injective f ∧
      (∀ x, f x = x.val * t^n) ∧ (W^n).map f = V^n := by
  let i := (homogeneousChart V ht).val
  let f := (LinearMap.mul F T (t^n)).comp i.toLinearMap
  refine ⟨f,fun _ _ e => Subtype.ext (mul_left_cancel₀ (pow_ne_zero n ht0) e),
    fun a => mul_comm _ _,?_⟩
  have hmul (P : Submodule F T) :
      P.map (LinearMap.mul F T (t^n)) = (F ∙ t^n) * P := by
    ext x
    rw [mem_span_singleton_mul,mem_map]
    rfl
  unfold f i
  rw [Submodule.map_comp,hmul,Submodule.map_pow,hw,mul_pow,Submodule.span_pow,
    Set.singleton_pow,←mul_assoc,span_mul_span,Set.singleton_mul_singleton,
    inv_pow,mul_inv_cancel₀ (pow_ne_zero _ ht0),←Submodule.one_eq_span,one_mul]

theorem PrimeLayers.affine_rank (h : PrimeLayers V I) (ht : t ∈ V) (hne : t ∉ I 1)
    {E : Type} [Field E] [Algebra F E] {p : homogeneousChart V ht →ₐ[F] E}
    (hp : ∀ a, p a = 0 ↔ a.val ∈ fractionsOf I t)
    {W : Submodule F (homogeneousChart V ht)} (hW : W.FG)
    (hw : W.map (homogeneousChart V ht).val.toLinearMap = (F ∙ t⁻¹) * V)
    (n : ℕ) :
    growth (W.map p.toLinearMap) n = growth V n - dim (I n) := by
  have h0 : t ≠ 0 := fun e => hne (e.symm ▸ zero_mem _)
  obtain ⟨f,hf,he,hf'⟩ := scaled_chart ht h0 hw n
  have ker : (W^n ⊓ LinearMap.ker p.toLinearMap).map f = I n := by
    ext x
    constructor
    · rintro ⟨a,⟨ha,hk⟩,rfl⟩
      have ht' : a.val*t^n ∈ V^n := he a ▸ hf' ▸ Submodule.mem_map_of_mem ha
      rw [he]
      exact (h.mem_fraction ht hne ht').mp ((hp a).mp hk)
    · intro hx
      obtain ⟨a,ha,rfl⟩ := show x ∈ (W^n).map f from hf'.symm ▸ h.le n hx
      exact ⟨a,⟨ha,(hp a).mpr ⟨n,(he a) ▸ hx⟩⟩,rfl⟩
  have hr := rank_nullity p.toLinearMap (W^n) (hW.pow n)
  have hw' := dim_map (U := W^n) f hf
  have hk := dim_map (U := W^n ⊓ LinearMap.ker p.toLinearMap) f hf
  rw [ker] at hk
  rw [hf'] at hw'
  unfold growth
  rw [←Submodule.map_pow]
  omega

variable {m : ℕ} {x : Fin m → T} {a : Fin m → F}

set_option maxHeartbeats 900000 in
theorem PrimeLayers.realize (h : PrimeLayers (space F x) I)
    {j : Fin m} (hj : x j ∉ I 1)
    (hq : ∑ i, algebraMap F T (a i) * x i ^ 2 ∈ I 2) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (z : Fin m → E),
      z ≠ 0 ∧ (∑ i, algebraMap F E (a i) * z i ^ 2) = 0 ∧
      ∀ n, growth (space F z) n = growth (space F x) n - dim (I n) := by
  let t := x j
  have ht : t ∈ space F x := subset_span ⟨j,rfl⟩
  have h0 : t ≠ 0 := fun e => hj (show t ∈ I 1 by rw [e]; exact zero_mem _)
  let S := homogeneousChart (space F x) ht
  obtain ⟨E,_,_,p,hp⟩ := h.affine_map ht hj
  have hu (i) : t⁻¹ * x i ∈ S := by
    refine ⟨1,?_⟩
    change t⁻¹ * x i * t^1 ∈ space F x ^ 1
    rw [pow_one,pow_one,mul_comm _ (x i),mul_assoc,inv_mul_cancel₀ h0,mul_one]
    exact subset_span ⟨i,rfl⟩
  let y : Fin m → S := fun i => ⟨_,hu i⟩
  refine ⟨E,inferInstance,inferInstance,fun i => p (y i),?_,?_,?_⟩
  · intro he
    have h1 : y j = 1 := Subtype.ext (inv_mul_cancel₀ h0)
    have he' : p (y j) = 0 := congrFun he j
    rw [h1,map_one] at he'
    exact one_ne_zero he'
  · have hq' : p (∑ i, algebraMap F S (a i) * y i ^ 2) = 0 := by
      apply (hp _).mpr
      refine ⟨2,?_⟩
      change (S.val (∑ i, algebraMap F S (a i) * y i ^ 2)) * t^2 ∈ I 2
      simp only [map_sum,map_mul,map_pow,AlgHom.commutes,Finset.sum_mul]
      have he (i) : algebraMap F T (a i) * S.val (y i)^2 * t^2 =
          algebraMap F T (a i) * x i^2 := by
        rw [mul_assoc,←mul_pow,show S.val (y i) * t = x i by
          change t⁻¹ * x i * t = x i
          rw [mul_comm _ (x i),mul_assoc,inv_mul_cancel₀ h0,mul_one]]
      simpa only [he] using hq
    have he (i) : p (algebraMap F S (a i)) = algebraMap F E (a i) := p.commutes _
    simpa only [map_sum,map_mul,map_pow,he] using hq'
  · let W := span F (Set.range y)
    have hw : W.map S.val.toLinearMap = (F ∙ t⁻¹) * space F x := by
      rw [show W = span F (Set.range y) from rfl,Submodule.map_span,←Set.range_comp]
      exact line_scale_span F t⁻¹ x
    have he : space F (fun i => p (y i)) = W.map p.toLinearMap := by
      unfold W
      rw [Submodule.map_span,←Set.range_comp]
      rfl
    rw [he]
    exact h.affine_rank ht hj hp (fg_span (Set.finite_range y)) hw

end Kap15.Hilbert
