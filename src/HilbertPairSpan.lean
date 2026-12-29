import PerpSelect

/-! The scalars supplied by orthogonal pairs span the degree-two products. -/
namespace Kap15.Hilbert
open Module Filter Submodule
open scoped Pointwise

variable {F L R : Type} [Field F] [CharZero F] [Field L] [Algebra F L]
    [AddCommGroup R] [Module F R] {B : R →ₗ[F] R →ₗ[F] F}
    {g : R →ₗ[F] L} {Z : Submodule F L}

theorem pair_mem (B : R →ₗ[F] R →ₗ[F] F) (g : R →ₗ[F] L) (v w : R) :
    pairScalar B g v w ∈ g.range^2 := by
  rw [pow_two]
  have hv : g v ∈ g.range := ⟨v,rfl⟩
  have hw : g w ∈ g.range := ⟨w,rfl⟩
  rw [show pairScalar B g v w = B w w • (g v * g v) -
    (2 * B v w) • (g v * g w) + B v v • (g w * g w) from by
      simp only [pairScalar,Algebra.smul_def,map_mul,map_ofNat]
      ring]
  exact add_mem (sub_mem (smul_mem _ _ (mul_mem_mul hv hv))
    (smul_mem _ _ (mul_mem_mul hv hw))) (smul_mem _ _ (mul_mem_mul hw hw))

theorem pair_symm (hs : ∀ v w, B v w = B w v) (v w : R) :
    pairScalar B g v w = pairScalar B g w v := by
  unfold pairScalar
  rw [hs w v]
  ring

theorem pair_open (hs : ∀ v w, B v w = B w v) {v w : R} (h : pairScalar B g v w ∉ Z) :
    ∀ᶠ r in general F R, ∀ᶠ t in general F R, pairScalar B g r t ∉ Z := by
  have aux {v w : R} (h : pairScalar B g v w ∉ Z) :
      ∀ᶠ r in general F R, pairScalar B g r w ∉ Z := by
    apply general_event ⟨v,h⟩
    intro r hr u
    let y := 2*g r*g u*algebraMap F L (B w w) -
      2*g w*(g u*algebraMap F L (B r w)+g r*algebraMap F L (B u w)) +
      g w^2*algebraMap F L (B r u+B u r)
    filter_upwards [avoid_quadratic hr y (pairScalar B g u w)] with t ht
    convert ht using 2
    simp only [pairScalar,y,map_add,LinearMap.add_apply,LinearMap.smul_apply,map_smul,
      smul_eq_mul,Algebra.smul_def,map_pow,map_mul]
    ring
  filter_upwards [aux h] with r hr
  rw [pair_symm hs] at hr
  filter_upwards [aux hr] with t ht
  rwa [pair_symm hs]

theorem pair_square [FiniteDimensional F R] (hd : 3 ≤ finrank F R)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, (∀ w, B v w = 0) → v = 0)
    (h : ∀ v w, pairScalar B g v w ∈ Z) (u : R) : (g u)^2 ∈ Z := by
  by_contra hu
  have he : ∀ᶠ v in general F R, (g v)^2 ∉ Z := by
    apply general_event ⟨u,hu⟩
    intro v hv w
    filter_upwards [avoid_quadratic hv (2*g v*g w) (g w^2)] with t ht
    convert ht using 2
    rw [map_add,map_smul,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_pow]
    ring
  obtain ⟨x,hx,hx'⟩ := (he.and (nonisotropic_generic (show 0 < finrank F R by omega) hs hn)).exists
  obtain ⟨y,z,hy,hz,hxy,hxz,hyz⟩ := orthogonal_triple hd hs hn hx'
  have hh := Z.sub_mem (Z.add_mem (Z.smul_mem (B z z) (h x y))
    (Z.smul_mem (B y y) (h x z))) (Z.smul_mem (B x x) (h y z))
  have e : B z z • pairScalar B g x y + B y y • pairScalar B g x z -
      B x x • pairScalar B g y z = (2 * B y y * B z z) • (g x)^2 := by
    simp only [pairScalar,hxy,hxz,hyz,map_zero,Algebra.smul_def,map_mul,map_ofNat]
    ring
  rw [e] at hh
  exact hx ((Z.smul_mem_iff (mul_ne_zero (mul_ne_zero two_ne_zero hy) hz)).mp hh)

theorem pair_span [FiniteDimensional F R] (hd : 3 ≤ finrank F R)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, (∀ w, B v w = 0) → v = 0)
    (h : ∀ v w, pairScalar B g v w ∈ Z) : g.range^2 ≤ Z := by
  rw [pow_two]
  refine Submodule.mul_le.mpr ?_
  rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
  have he := pair_square hd hs hn h
  have hvw := Z.sub_mem (Z.sub_mem (he (v+w)) (he v)) (he w)
  apply (Z.smul_mem_iff (two_ne_zero : (2:F) ≠ 0)).mp
  convert hvw using 1
  rw [map_add,Algebra.smul_def,map_ofNat]
  ring

end Kap15.Hilbert
