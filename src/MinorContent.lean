import LineContent

/-!
# Relations on a column and the content of full minors
-/

noncomputable section
namespace Kap15.Section
open Submodule Matrix
variable {R : Type} [CommRing R] [IsDomain R]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def rows (v : κ → ι → R) (σ : ι → κ) : Matrix ι ι R :=
  Matrix.of (fun i => v (σ i))

def minor (v : κ → ι → R) (σ : ι → κ) := (rows v σ).det

def labels (ι : Type) [Fintype ι] [DecidableEq ι] (s : Finset κ) : Finset (ι → κ) :=
  Finset.univ.filter fun σ => ∀ i, σ i ∈ s

@[simp] theorem mem_labels {s : Finset κ} {σ : ι → κ} :
    σ ∈ labels ι s ↔ ∀ i, σ i ∈ s := by simp [labels]

omit [IsDomain R] [Fintype κ] [DecidableEq κ] in
theorem cramer_minor (v : κ → ι → R) (σ : ι → κ) (j : κ) (i : ι) :
    (rows v σ)ᵀ.cramer (v j) i = minor v (Function.update σ i j) := by
  rw [cramer_transpose_apply,minor]
  congr 1
  ext k l
  rw [updateRow_apply]
  by_cases h : k = i <;> simp [h,rows]

omit [IsDomain R] [Fintype κ] [DecidableEq κ] in
theorem minor_inj {v : κ → ι → R} {σ : ι → κ} (hn : minor v σ ≠ 0) :
    Function.Injective σ := by
  intro i j he
  by_contra hij
  apply hn
  exact Matrix.det_zero_of_row_eq hij (congrArg v he)

omit [Fintype κ] [DecidableEq κ] in
theorem minor_span {v : κ → ι → R} {σ : ι → κ} {a t : R} (ha : a ≠ 0)
    (ht : minor v σ = a * t) {j : κ}
    (h : ∀ i, a ∣ minor v (Function.update σ i j)) :
    ∃ c : ι → R, (∀ i, minor v (Function.update σ i j) = a * c i) ∧
      t • v j = ∑ i, c i • v (σ i) := by
  choose c hc using h
  refine ⟨c,hc,?_⟩
  have hm := (rows v σ)ᵀ.mulVec_cramer (v j)
  have he : (rows v σ)ᵀ.cramer (v j) = a • c :=
    funext fun i => (cramer_minor v σ j i).trans (hc i)
  rw [he,mulVec_transpose,smul_vecMul,vecMul_eq_sum,det_transpose,←show minor v σ =
    (rows v σ).det from rfl,ht,mul_smul] at hm
  ext i
  exact mul_left_cancel₀ ha (congrFun hm.symm i)

variable [NormalizedGCDMonoid R]

def content (v : κ → ι → R) (s : Finset κ) : R := (labels ι s).gcd (minor v)

variable {v : κ → ι → R} {σ : ι → κ} {s : Finset κ} {j : κ}

omit [IsDomain R] in
theorem content_minor (hs : ∀ i, σ i ∈ s) : content v s ∣ minor v σ :=
  Finset.gcd_dvd (mem_labels.mpr hs)

theorem content_ne (hs : ∀ i, σ i ∈ s) (hn : minor v σ ≠ 0) : content v s ≠ 0 := by
  intro h
  exact hn (zero_dvd_iff.mp (h ▸ content_minor (v := v) hs))

theorem content_mono {t : Finset κ} (hst : s ⊆ t) : content v t ∣ content v s :=
  Finset.dvd_gcd (fun _ h => content_minor fun i => hst (mem_labels.mp h i))

omit [Fintype ι] [Fintype κ] in
theorem insert_update (hs : ∀ i, σ i ∈ s) (j : κ) (i k : ι) :
    Function.update σ i j k ∈ insert j s := by
  by_cases h : k = i <;> simp [h,hs]

theorem content_condition {p : R} (h : p • v j ∈ span R (v '' (s : Set κ))) :
    content v s ∣ p * content v (insert j s) := by
  apply content_dvd
  intro τ hτ
  have he := mem_labels.mp hτ
  by_cases ht : minor v τ = 0
  · rw [ht,mul_zero];exact dvd_zero _
  by_cases hj : ∃ i, τ i = j
  · obtain ⟨i,hi⟩ := hj
    have hj' (k : ι) (hne : k ≠ i) : τ k ∈ s :=
      (Finset.mem_insert.mp (he k)).resolve_left fun e => hne (minor_inj ht (e.trans hi.symm))
    let f := (rows v τ)ᵀ.cramer
    have hz (x) (hx : x ∈ span R (v '' (s : Set κ))) : content v s ∣ f x i := by
      induction hx using span_induction with
      | mem x hx =>
        obtain ⟨k,hk,rfl⟩ := hx
        rw [show f (v k) i = _ from cramer_minor v τ k i]
        apply content_minor
        intro l
        by_cases hli : l = i
        · rw [hli,Function.update_self]; exact hk
        · rw [Function.update_of_ne hli]; exact hj' _ hli
      | zero => simp
      | add x y _ _ hx hy => rw [map_add,Pi.add_apply]; exact dvd_add hx hy
      | smul r x _ hx =>
        rw [map_smul,Pi.smul_apply,smul_eq_mul]
        exact dvd_mul_of_dvd_right hx _
    have hx := hz _ h
    rw [map_smul,Pi.smul_apply,smul_eq_mul,show f (v j) i = _ from cramer_minor v τ j i,
      ←hi,Function.update_eq_self] at hx
    exact hx
  · exact dvd_mul_of_dvd_right (content_minor fun i =>
      (Finset.mem_insert.mp (he i)).resolve_left fun e => hj ⟨i,e⟩) _

theorem relation_of_minor (hs : ∀ i, σ i ∈ s) {t : R}
    (ha : content v (insert j s) ≠ 0) (ht : minor v σ = content v (insert j s) * t) :
    ∃ c : ι → R, (∀ i, minor v (Function.update σ i j) = content v (insert j s) * c i) ∧
      t • v j = ∑ i, c i • v (σ i) :=
  minor_span ha ht fun i => content_minor (insert_update hs j i)

end Kap15.Section
#print axioms Kap15.Section.content_condition
#print axioms Kap15.Section.relation_of_minor
