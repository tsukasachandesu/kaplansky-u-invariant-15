import CutGrid

/-!
# Cutting systems of any finite growth order
-/

namespace Kap15.Hilbert
open Module Submodule Filter Kap15.Hilbert.Graded
open scoped Pointwise
variable {F L R : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup R] [Module F R]
  [FiniteDimensional F R] {V J : Submodule F L}

namespace CutN
open Cut
variable {a : L} {b : F} {D k : ℕ}

theorem power_mem {p : Grid D k → F} {s : Fin (D+1) → L} {t : Fin (D+1) → F}
    (h : ∀ i, Cong V J a b 1 (s i) (t i)) (ha : a ∈ V)
    (he : ∑ i, p i • monomial s i = 0) (hn : (∑ i, p i * monomial t i) ≠ 0) :
    a^(((D+1)*k)+1) ∈ V^((D+1)*k) * J := by
  let f := algebraMap F L
  let z := ∑ i, p i * monomial t i
  let r := ((D+1)*k)
  have hsum : ∑ i, p i • (a * (f (b^r) * monomial s i - f (monomial t i) * a^r)) ∈ V^r * J :=
    sum_mem fun i _ => smul_mem _ _ (mono_cong h ha i).rem
  have h₁ : (-z) • a^(r+1) ∈ V^r * J := by
    convert hsum using 1
    have hh : (∑ i, f (p i) * monomial s i) = 0 := by
      simpa only [Algebra.smul_def] using he
    calc
      _ = a * (f (b^r) * (∑ i, f (p i) * monomial s i) - f z * a^r) := by
        rw [hh,mul_zero,zero_sub,Algebra.smul_def,map_neg,pow_succ]
        ring
      _ = _ := by
        simp only [z,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,
          Algebra.smul_def]
        exact Finset.sum_congr rfl fun _ _ => by unfold f;ring
  have h₀ : -z ≠ 0 := neg_ne_zero.mpr hn
  simpa only [inv_smul_smul₀ h₀] using smul_mem (V^r * J) (-z)⁻¹ h₁

theorem relation_cut (g : R →ₗ[F] L) (h : ∃ N : ℕ, V^(N+1) = g.range * V^N)
    (hgV : g.range ≤ V) (ℓ : R →ₗ[F] F) (u : Fin (D+1) → R)
    {k : ℕ} {p : Grid D k → F}
    (he : ∑ i, p i • monomial (g ∘ u) i = 0)
    (hn : (∑ i, p i * monomial (ℓ ∘ u) i) ≠ 0) :
    ∃ N : ℕ, V^(N+1) = (g.comp ℓ.ker.subtype).range * V^N := by
  let J := (g.comp ℓ.ker.subtype).range
  have hj : J ≤ V := by rintro _ ⟨v,rfl⟩;exact hgV ⟨v,rfl⟩
  apply Cut.descent _ h hgV hj
  · rintro _ ⟨r,rfl⟩
    have hr : g r ∈ V := hgV ⟨r,rfl⟩
    refine ⟨(D+1)*k,power_mem (b := ℓ r) ?_ hr he hn⟩
    intro i
    refine ⟨by rw [pow_one];exact hgV ⟨u i,rfl⟩,?_⟩
    simp only [pow_one,Function.comp_apply]
    apply mul_mem_mul hr
    have hm : ℓ r • u i - ℓ (u i) • r ∈ ℓ.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
    refine ⟨⟨_,hm⟩,?_⟩
    change g (ℓ r • u i - ℓ (u i) • r) = _
    rw [map_sub,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def]
  · rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _

theorem coordinates (hR : D+1 ≤ finrank F R) (B : R →ₗ[F] R →ₗ[F] F)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ u : Fin (D+1) → R, ∃ f : R →ₗ[F] (Fin (D+1) → F),
      Function.Surjective f ∧ ∀ v, f v = B v ∘ u := by
  let e := Module.finBasis F R
  let j := Fin.castLE hR
  let u := fun i => e (j i)
  let f : R →ₗ[F] (Fin (D+1) → F) := LinearMap.pi fun i => B.flip (u i)
  have hi : Function.Injective B :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x h =>
      hn x fun y => DFunLike.congr_fun h y)
  have hs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank F R = finrank F (R →ₗ[F] F) from Subspace.dual_finrank_eq.symm)).mp hi
  refine ⟨u,f,?_,fun _ => rfl⟩
  intro v
  let g := fun i => v (Function.invFun j i)
  obtain ⟨z,hz⟩ := hs (e.constr F g)
  refine ⟨z,?_⟩
  funext i
  change B z (e (j i)) = v i
  rw [hz,Module.Basis.constr_basis]
  unfold g
  rw [Function.leftInverse_invFun (Fin.castLE_injective hR) i]

end CutN

theorem general_cutN {D : ℕ} [Infinite F] (hv : V.FG) (hg : TailDeg D (growth V))
    (hR : D+1 ≤ finrank F R) (g : R →ₗ[F] L)
    (h : ∃ N : ℕ, V^(N+1) = g.range * V^N) (hgV : g.range ≤ V)
    (B : R →ₗ[F] R →ₗ[F] F) (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∀ᶠ v in general F R, ∃ N : ℕ, V^(N+1) = (g.comp (B v).ker.subtype).range * V^N := by
  obtain ⟨u,f,hf,he⟩ := CutN.coordinates hR B hn
  obtain ⟨k,p,hp,hp'⟩ := CutN.relation hv hg (u := g ∘ u) (fun i => hgV ⟨u i,rfl⟩)
  filter_upwards [CutN.generic f hf hp'] with v h₀
  rw [he] at h₀
  exact CutN.relation_cut g h hgV (B v) u hp h₀

theorem general_cut4 [Infinite F] (hv : V.FG) (hg : TailDeg 4 (growth V))
    (hR : 5 ≤ finrank F R) (g : R →ₗ[F] L)
    (h : ∃ N : ℕ, V^(N+1) = g.range * V^N) (hgV : g.range ≤ V)
    (B : R →ₗ[F] R →ₗ[F] F) (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∀ᶠ v in general F R, ∃ N : ℕ, V^(N+1) = (g.comp (B v).ker.subtype).range * V^N :=
  general_cutN hv hg hR g h hgV B hn

#print axioms general_cutN
#print axioms general_cut4
end Kap15.Hilbert
