import TightColumn
import SpanBound

/-!
# The change of a section's Hilbert function on adding one column
-/

noncomputable section
namespace Kap15.Section
open Submodule Hilbert Hilbert.Graded
open scoped Pointwise

variable {F R : Type} [Field F] [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    [UniqueFactorizationMonoid R] [Algebra F R]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : Submodule F R} {deg : R → ℕ} {d : ℕ}
    {v : κ → ι → R} {w : κ → ℕ} {σ : ι → κ} {j : κ} {s : Finset κ}

theorem second_relation {h p : R} (hp : p ≠ 0) (hs : ∀ i, σ i ∈ s)
    (ha : content v (insert j s) ≠ 0) (hb : content v s ≠ 0)
    (hh : content v s = content v (insert j s) * h)
    (hσ : minor v σ = content v s * p) :
    ∃ q : R, q ≠ 0 ∧ IsRelPrime p q ∧ (h*q) • v j ∈ span R (v '' (s : Set κ)) := by
  let B := span R (v '' (s : Set κ))
  let J : Ideal R := B.comap (LinearMap.toSpanSingleton R (ι → R) (h • v j))
  have hJ (z) : z ∈ J ↔ (h*z) • v j ∈ B := by
    change z • (h • v j) ∈ B ↔ _
    rw [mul_comm h z,mul_smul]
  have he (τ : ι → κ) (ht : ∀ i, τ i ∈ s) (z : R) (hz : minor v τ = content v s * z) :
      z ∈ J := by
    obtain ⟨c,_,hc⟩ := relation_of_minor ht ha
      (t := h*z) (by rw [hz,hh,mul_assoc])
    rw [hJ,hc]
    exact sum_mem fun i _ => B.smul_mem _ (subset_span ⟨_,ht i,rfl⟩)
  have hx (q : R) (hq : Prime q) : ∃ r ∈ J, ¬q ∣ r := by
    by_contra! hq'
    have hd : content v s * q ∣ content v s := by
      apply Finset.dvd_gcd
      intro τ hτ
      have ht := mem_labels.mp hτ
      obtain ⟨z,hz⟩ := content_minor (v := v) ht
      have hdiv := hq' z (he τ ht z hz)
      rw [hz]
      exact mul_dvd_mul_left _ hdiv
    exact hq.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hb).mp
      (by rw [mul_one];exact hd)))
  obtain ⟨q,hq,hq',hr⟩ := avoid hp J (he σ hs p hσ) hx
  exact ⟨q,hq',hr,(hJ q).mp hq⟩

def countCols (V : Submodule F R) (w : κ → ℕ) (v : κ → ι → R) (s : Finset κ) : Seq :=
  fun n => dim (band V w v s n)

set_option maxHeartbeats 650000 in
theorem add_column (hv : LinearGrowth V deg d) (hm : Tight deg w v σ)
    (hs : ∀ i, σ i ∈ s) (j : κ) :
    Lead d (countCols V w v (insert j s) - countCols V w v s)
      ((deg (content v s) : ℤ) - deg (content v (insert j s))) := by
  have hi : s ⊆ insert j s := Finset.subset_insert _ _
  have ha := content_ne (s := insert j s) (fun i => hi (hs i)) hm.ne
  have hb := content_ne hs hm.ne
  obtain ⟨h,hh⟩ := content_mono (v := v) hi
  obtain ⟨p,hp⟩ := content_minor (v := v) hs
  have hn : h ≠ 0 := fun he => hb (by rw [hh,he,mul_zero])
  have hp' : p ≠ 0 := fun he => hm.ne (by rw [hp,he,mul_zero])
  obtain ⟨q,hq,hr,hu⟩ := second_relation hp' hs ha hb hh hp
  let U := relation V w v s j
  have he : countCols V w v (insert j s) - countCols V w v s =
      (fun n => growth V (n+w j) - dim (U n)) := funext (difference hv.fg w v s j)
  have hg : PolyTail (countCols V w v (insert j s) - countCols V w v s) :=
    (band_poly hv.fg w v _).sub (band_poly hv.fg w v _)
  rw [he] at hg ⊢
  rw [show (deg (content v s) : ℤ) - deg (content v (insert j s)) = deg h by
    rw [hh,hv.mul ha hn];omega]
  refine increment hv hn hp' hq hr (fun _ => inf_le_left) ?_ ?_ (slack_relation hv hu w) hg
  · intro n x hx
    have hspan : x • v j ∈ span R (v '' (s : Set κ)) :=
      (band_span V w v s n) hx.2
    have hx' := content_condition hspan
    rw [hh,mul_comm x] at hx'
    exact (mul_dvd_mul_iff_left ha).mp hx'
  · intro n k hk
    exact exact_relation hv hm hs (p := h*p) (by rw [hp,hh,mul_assoc]) n k
      (by rw [hv.mul hn hp',hk])

end Kap15.Section
#print axioms Kap15.Section.add_column
