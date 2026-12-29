import LineOpen
import PairAction

/-! Selecting non-isotropic vectors and restricting to their perpendiculars. -/
namespace Kap15.Hilbert
open Module Filter

variable {F R : Type} [Field F] [CharZero F] [AddCommGroup R] [Module F R]
   {B : R →ₗ[F] R →ₗ[F] F}

theorem perpendicular_rank [FiniteDimensional F R] (B : R →ₗ[F] R →ₗ[F] F) (v : R) :
    finrank F R ≤ finrank F (LinearMap.ker (B v)) + 1 := by
  have h := (B v).finrank_range_add_finrank_ker
  have k := (B v).range.finrank_le
  rw [finrank_self] at k
  omega

theorem perpendicular_nondeg (hs : ∀ v w, B v w = B w v)
    (hn : ∀ v, (∀ w, B v w = 0) → v = 0) {v : R} (hv : B v v ≠ 0) :
    ∀ u : LinearMap.ker (B v), (∀ w : LinearMap.ker (B v), B u.val w.val = 0) → u = 0 := by
  intro u h
  apply Subtype.ext
  apply hn
  intro z
  let k := B v z / B v v
  have he : z - k • v ∈ (B v).ker := by
    rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hv).symm
  have hu := h ⟨_,he⟩
  change B u.val (z-k • v) = 0 at hu
  rwa [map_sub,map_smul,hs _ v,show B v u.val = 0 from u.property,smul_zero,sub_zero] at hu

theorem nonisotropic_generic [FiniteDimensional F R] (hr : 0 < finrank F R)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, (∀ w, B v w = 0) → v = 0) :
    ∀ᶠ v in general F R, B v v ≠ 0 := by
  apply general_event
  · by_contra! h
    have h0 (x y : R) : B x y = 0 := by
      have e := h (x+y)
      simp only [map_add,LinearMap.add_apply,h x,h y,hs y x] at e
      exact (mul_eq_zero.mp (show (2:F)*B x y = 0 by linear_combination e)).resolve_left two_ne_zero
    have : Nontrivial R := Module.finrank_pos_iff.mp hr
    obtain ⟨x,hx⟩ := exists_ne (0 : R)
    exact hx (hn x (h0 x))
  · intro x hx y
    have h := avoid_quadratic (U := (⊥ : Submodule F F)) (x := B x x)
      (by simpa using hx) (B x y + B y x) (B y y)
    filter_upwards [h] with t ht
    intro he
    apply ht
    rw [Submodule.mem_bot]
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at he ⊢
    linear_combination he

theorem orthogonal_triple [FiniteDimensional F R] (hr : 3 ≤ finrank F R)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, (∀ w, B v w = 0) → v = 0)
    {v : R} (hv : B v v ≠ 0) :
    ∃ w z, B w w ≠ 0 ∧ B z z ≠ 0 ∧ B v w = 0 ∧ B v z = 0 ∧ B w z = 0 := by
  let R' := LinearMap.ker (B v)
  let T := LinearMap.BilinForm.restrict B R'
  have ht : ∀ w z, T w z = T z w := fun w z => hs _ _
  have htn : ∀ w, (∀ z, T w z = 0) → w = 0 := perpendicular_nondeg hs hn hv
  have h1 : 2 ≤ finrank F R' := by have h := perpendicular_rank B v; unfold R'; omega
  obtain ⟨w,hw⟩ := (nonisotropic_generic (show 0 < finrank F R' by omega) ht htn).exists
  let R'' := LinearMap.ker (T w)
  let T' := LinearMap.BilinForm.restrict T R''
  have ht' : ∀ z t, T' z t = T' t z := fun z t => ht _ _
  have htn' : ∀ z, (∀ t, T' z t = 0) → z = 0 := perpendicular_nondeg ht htn hw
  have h2 : 0 < finrank F R'' := by have := perpendicular_rank T w; unfold R''; omega
  obtain ⟨z,hz⟩ := (nonisotropic_generic h2 ht' htn').exists
  exact ⟨w.val,z.val.val,hw,hz,w.property,z.val.property,z.property⟩

end Kap15.Hilbert
