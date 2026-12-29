import ColumnBand
import MinorContent

/-!
# A maximal weighted minor gives a relation with a sharp degree bound
-/

noncomputable section
namespace Kap15.Section
open Submodule Hilbert Hilbert.Graded
open scoped Pointwise

variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {V : Submodule F R} {deg : R → ℕ} {d : ℕ}
    {v : κ → ι → R} {w : κ → ℕ} {σ : ι → κ} {j : κ} {s : Finset κ}

def score (deg : R → ℕ) (w : κ → ℕ) (v : κ → ι → R) (σ : ι → κ) :=
  deg (minor v σ) + ∑ i, w (σ i)

structure Tight (deg : R → ℕ) (w : κ → ℕ) (v : κ → ι → R) (σ : ι → κ) : Prop where
  ne : minor v σ ≠ 0
  top : ∀ τ, minor v τ ≠ 0 → score deg w v τ ≤ score deg w v σ

omit [DecidableEq κ] in
theorem update_sum (w : κ → ℕ) (σ : ι → κ) (i : ι) (j : κ) :
    (∑ k, w (Function.update σ i j k)) + w (σ i) = (∑ k, w (σ k)) + w j := by
  have he : ∑ k ∈ Finset.univ.erase i, w (Function.update σ i j k) =
      ∑ k ∈ Finset.univ.erase i, w (σ k) :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [← Finset.add_sum_erase _ (fun k => w (σ k)) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k => w (Function.update σ i j k)) (Finset.mem_univ i),
    he,Function.update_self]
  omega

omit [DecidableEq κ] in
theorem exists_tight [Fintype κ] (deg : R → ℕ) (w : κ → ℕ)
    (hn : ∃ σ, minor v σ ≠ 0) : ∃ σ, Tight deg w v σ := by
  classical
  let T := Finset.univ.filter (fun σ => minor v σ ≠ 0)
  have hm (τ) : τ ∈ T ↔ minor v τ ≠ 0 := by simp [T]
  obtain ⟨σ,hσ⟩ := hn
  obtain ⟨τ,ht,he⟩ := Finset.exists_max_image T (score deg w v) ⟨σ,(hm _).mpr hσ⟩
  exact ⟨τ,(hm _).mp ht,fun ρ hρ => he _ ((hm _).mpr hρ)⟩

variable [IsDomain R]

omit [DecidableEq κ] in
theorem Tight.bound (h : Tight deg w v σ) (hv : LinearGrowth V deg d) {a t c : R}
    (ha : a ≠ 0) (ht : minor v σ = a * t) {i : ι}
    (hc : minor v (Function.update σ i j) = a * c) (hn : c ≠ 0) :
    deg c + w j ≤ deg t + w (σ i) := by
  have hne : t ≠ 0 := fun he => h.ne (by rw [ht,he,mul_zero])
  have hu := h.top _ (hc.symm ▸ mul_ne_zero ha hn : minor v (Function.update σ i j) ≠ 0)
  rw [score,score,hc,ht,hv.mul ha hn,hv.mul ha hne] at hu
  have := update_sum w σ i j
  omega

variable [Fintype κ] [NormalizedGCDMonoid R]

def relation (V : Submodule F R) (w : κ → ℕ) (v : κ → ι → R)
    (s : Finset κ) (j : κ) (n : ℕ) : Submodule F R :=
  V^(n+w j) ⊓ (band V w v s n).comap (scale F (v j))

omit [DecidableEq ι] [Fintype κ] [NormalizedGCDMonoid R] in
theorem difference (hv : V.FG) (w : κ → ℕ) (v : κ → ι → R)
    (s : Finset κ) (j : κ) (n : ℕ) :
    dim (band V w v (insert j s) n) - dim (band V w v s n) =
    growth V (n+w j) - dim (relation V w v s j n) := by
  rw [insert_band,relation,growth]
  by_cases hj : v j = 0
  · have he : scale (R := R) F (v j) = 0 := LinearMap.ext fun _ => by simp [scale_apply,hj]
    simp [he]
  have hi : Function.Injective (scale (R := R) F (v j)) := smul_left_injective R hj
  have he := dim_sup ((V^(n+w j)).map (scale F (v j))) (band V w v s n)
    ((hv.pow _).map _) (band_fg hv)
  rw [map_inf_eq_map_inf_comap,dim_map _ hi,dim_map _ hi] at he
  omega

theorem exact_relation (hv : LinearGrowth V deg d) (hm : Tight deg w v σ)
    (hs : ∀ i, σ i ∈ s) {p : R} (ht : minor v σ = content v (insert j s) * p)
    (n k : ℕ) (hk : deg p + k = n+w j) :
    (F ∙ p) * V^k ≤ relation V w v s j n := by
  have ha := content_ne (s := insert j s) (fun i => Finset.mem_insert_of_mem (hs i)) hm.ne
  obtain ⟨c,hc,hp⟩ := relation_of_minor hs ha ht
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_span_singleton_mul.mp hx
  refine ⟨?_,?_⟩
  · rw [←hk,pow_add]
    exact mul_mem_mul (hv.mem.mpr le_rfl) hr
  · change (p*r) • v j ∈ band V w v s n
    rw [mul_comm,mul_smul,hp,Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [←mul_smul]
    refine into_band (hs i) ?_
    by_cases hci : c i = 0
    · rw [hci,mul_zero];exact zero_mem _
    have he := hm.bound hv ha ht (hc i) hci
    refine power_grows hv.one (show k+deg (c i) ≤ n+w (σ i) by omega) ?_
    dsimp only
    rw [pow_add]
    exact mul_mem_mul hr (hv.mem.mpr le_rfl)

omit [DecidableEq ι] [Fintype κ] [NormalizedGCDMonoid R] [Fintype ι] [DecidableEq κ] [IsDomain R] in
theorem slack_relation (hv : LinearGrowth V deg d) {p : R}
    (h : p • v j ∈ span R (v '' (s : Set κ))) (w : κ → ℕ) :
    ∃ t, ∀ k, (F ∙ p) * V^k ≤ relation V w v s j (t+k) := by
  obtain ⟨n,hn⟩ := band_exhaust hv h w
  refine ⟨max n (deg p),fun k x hx => ?_⟩
  obtain ⟨r,hr,rfl⟩ := mem_span_singleton_mul.mp hx
  refine ⟨?_,?_⟩
  · refine power_grows hv.one (show deg p+k ≤ max n (deg p)+k+w j by omega) ?_
    dsimp only
    rw [pow_add]
    exact mul_mem_mul (hv.mem.mpr le_rfl) hr
  · change (p*r) • v j ∈ band V w v s (max n (deg p)+k)
    rw [mul_comm,mul_smul,Nat.add_comm _ k,band_action]
    exact smul_mem_smul hr (band_mono hv w v s (le_max_left _ _) hn)

end Kap15.Section
#print axioms Kap15.Section.exact_relation
#print axioms Kap15.Section.slack_relation
