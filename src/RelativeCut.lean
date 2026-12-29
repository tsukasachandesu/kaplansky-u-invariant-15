import ModuleRelation
import ResidualReduction

/-! Dropping a direction from a system of operators on a quotient. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F L M R : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M]
    {V J T : Submodule F L} {U : Submodule F M} {Z : ℕ → Submodule F M}
    {D : ℕ} {f : Seq}

namespace ResidualCut
open CutN Cut
variable {a : L} {b : F} {D k : ℕ}

theorem power_mem (hz : Coherent V Z) {p : Grid D k → F} {s : Fin (D+1) → L} {t : Fin (D+1) → F}
    (h : ∀ i, Cong V J a b 1 (s i) (t i)) (ha : a ∈ V)
    (he : ∑ i, p i • monomial s i ∈ vanishes U Z ((D+1)*k)) (hn : (∑ i, p i * monomial t i) ≠ 0) :
    a^(((D+1)*k)+1) ∈ V^((D+1)*k) * J ⊔ vanishes U Z (((D+1)*k)+1) := by
  let f := algebraMap F L
  let z := ∑ i, p i * monomial t i
  let r := ((D+1)*k)
  have hsum : ∑ i, p i • (a * (f (b^r) * monomial s i - f (monomial t i) * a^r)) ∈ V^r * J :=
    sum_mem fun i _ => smul_mem _ _ (mono_cong h ha i).rem
  let A := vanishes (L := L) U Z (r+1)
  have h₁ : (-z) • a^(r+1) ∈ V^r * J ⊔ A := by
    let q := ∑ i, f (p i) * monomial s i
    have hh : q ∈ vanishes U Z r := by simpa only [Algebra.smul_def] using he
    have hA : -(a * (f (b^r) * q)) ∈ A := by
      apply neg_mem
      intro y hy
      rw [mul_smul,mul_smul,algebraMap_smul]
      exact hz _ (Submodule.smul_mem_smul ha (smul_mem _ _ (hh y hy)))
    refine Submodule.mem_sup.mpr ⟨_,hsum,_,hA,?_⟩
    have eq : (-z) • a^(r+1) - -(a * (f (b^r) * q)) =
        ∑ i, p i • (a * (f (b^r) * monomial s i - f (monomial t i) * a^r)) := by
      calc
        _ = a * (f (b^r) * (∑ i, f (p i) * monomial s i) - f z * a^r) := by
          rw [Algebra.smul_def,map_neg,pow_succ]
          unfold q
          ring
        _ = _ := by
          simp only [z,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,
            Algebra.smul_def]
          exact Finset.sum_congr rfl fun _ _ => by unfold f;ring
    exact (sub_eq_iff_eq_add.mp eq).symm
  have h₀ : -z ≠ 0 := neg_ne_zero.mpr hn
  simpa only [inv_smul_smul₀ h₀] using smul_mem (V^r * J ⊔ A) (-z)⁻¹ h₁


omit [FiniteDimensional F R] in
theorem relation_cut (g : R →ₗ[F] L) (h : ReductionOn V g.range U Z)
    (hgV : g.range ≤ V) (hz : Coherent V Z) (ℓ : R →ₗ[F] F) (u : Fin (D+1) → R)
    {k : ℕ} {p : Grid D k → F}
    (he : ∀ y ∈ U, (∑ i, p i • monomial (g ∘ u) i) • y ∈ Z ((D+1)*k))
    (hn : (∑ i, p i * monomial (ℓ ∘ u) i) ≠ 0) :
    ReductionOn V (g.comp ℓ.ker.subtype).range U Z := by
  let J := (g.comp ℓ.ker.subtype).range
  by_cases hzero : ∀ w, ℓ w = 0
  · have he : (g.comp ℓ.ker.subtype).range = g.range := by
      ext y
      exact ⟨fun ⟨x,hx⟩ => ⟨x.val,hx⟩,fun ⟨x,hx⟩ => ⟨⟨x,hzero x⟩,hx⟩⟩
    rwa [he]
  push Not at hzero
  obtain ⟨r,hr₀⟩ := hzero
  have heq : g.range = F ∙ (g r) ⊔ J := by
    apply le_antisymm
    · rintro _ ⟨w,rfl⟩
      let d := ℓ w / ℓ r
      have hm : w - d • r ∈ ℓ.ker := by
        rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hr₀,sub_self]
      refine mem_sup.mpr ⟨d • g r,mem_span_singleton.mpr ⟨d,rfl⟩,g (w-d • r),⟨⟨_,hm⟩,rfl⟩,?_⟩
      rw [map_sub,map_smul,add_sub_cancel]
    · exact sup_le (span_le.mpr (Set.singleton_subset_iff.mpr ⟨r,rfl⟩))
        (by rintro _ ⟨w,rfl⟩; exact ⟨w.val,rfl⟩)
  apply reduce h hgV hz (r := (D+1)*k)
  refine (span_power heq hgV _).trans (sup_le ?_ le_sup_left)
  apply span_le.mpr
  apply Set.singleton_subset_iff.mpr
  have hr : g r ∈ V := hgV ⟨r,rfl⟩
  apply power_mem (b := ℓ r) (s := g ∘ u) (p := p) hz _ hr he hn
  intro i
  refine ⟨by rw [pow_one];exact hgV ⟨u i,rfl⟩,?_⟩
  simp only [pow_one,Function.comp_apply]
  apply mul_mem_mul hr
  have hm : ℓ r • u i - ℓ (u i) • r ∈ ℓ.ker := by
    rw [LinearMap.mem_ker,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  refine ⟨⟨_,hm⟩,?_⟩
  change g (ℓ r • u i - ℓ (u i) • r) = _
  rw [map_sub,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def]

end ResidualCut

theorem general_cut_on [Infinite F] (hv : V.FG) (hu : U.FG)
    (hz : Coherent V Z) (hzle : ∀ n, Z n ≤ V^n • U)
    (hf' : ∀ n, dim (V^n • U) - dim (Z n) ≤ f n) (hg : TailDeg D f)
    (hR : D+1 ≤ finrank F R) (g : R →ₗ[F] L)
    (h : ReductionOn V g.range U Z) (hgV : g.range ≤ V)
    (B : R →ₗ[F] R →ₗ[F] F) (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∀ᶠ v in general F R, ReductionOn V (g.comp (B v).ker.subtype).range U Z := by
  obtain ⟨u,f,hf,he⟩ := CutN.coordinates hR B hn
  obtain ⟨k,p,hp,hp'⟩ := ResidualCut.relation hv hu hzle hf' hg (u := g ∘ u) (fun i => hgV ⟨u i,rfl⟩)
  filter_upwards [CutN.generic f hf hp'] with v h₀
  rw [he] at h₀
  exact ResidualCut.relation_cut g h hgV hz (B v) u hp h₀



end Kap15.Hilbert
end
