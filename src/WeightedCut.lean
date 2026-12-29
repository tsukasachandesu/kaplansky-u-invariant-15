import BasisColumn
import ColumnIncrease

/-!
# Weighted polynomial columns on a general affine line

Choose a maximal weighted minor. The same minor works after restriction.
After the independent columns the changes on both sides are given by
the decrease in the degree of the content of the minors.
-/

noncomputable section
namespace Kap15.Section
open Submodule Filter Hilbert Hilbert.Graded
open scoped Pointwise

variable {F E R S : Type} [Field F] [Field E]
    [CommRing R] [IsDomain R] [Algebra F R]
    [CommRing S] [IsDomain S] [Algebra E S]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : Submodule F R} {W : Submodule E S}
    {deg : R → ℕ} {deg' : S → ℕ} {d : ℕ}
    {f : R →+* S} {v : κ → ι → R} {w : κ → ℕ} {σ : ι → κ} {s : Finset κ}

theorem deg_associated (hv : LinearGrowth V deg d) {a b : R} (ha : a ≠ 0)
    (h : Associated a b) : deg a = deg b := by
  obtain ⟨u,rfl⟩ := h
  have hu : deg (u : R) = 0 := by
    have h1 : deg 1 ≤ 0 := hv.mem.mp (by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)
    have he := hv.mul u.ne_zero (u⁻¹).ne_zero
    rw [Units.mul_inv] at he
    omega
  rw [hv.mul ha u.ne_zero,hu,add_zero]

def mapped (f : R →+* S) (v : κ → ι → R) := fun j i => f (v j i)

omit [IsDomain R] [IsDomain S] [Fintype κ] [DecidableEq κ] in
theorem Tight.map (hm : Tight deg w v σ) (hi : Function.Injective f)
    (he : ∀ a, deg' (f a) = deg a) : Tight deg' w (mapped f v) σ := by
  have hmap (τ) : minor (mapped f v) τ = f (minor v τ) := map_minor f v τ
  refine ⟨?_,fun τ hτ => ?_⟩
  · rw [hmap];exact fun h => hm.ne (hi (h.trans (map_zero f).symm))
  · simp only [score,hmap,he]
    exact hm.top τ (fun hz => hτ (by rw [hmap,hz,map_zero]))

variable [NormalizedGCDMonoid R] [NormalizedGCDMonoid S]
    [UniqueFactorizationMonoid R] [UniqueFactorizationMonoid S]

omit [UniqueFactorizationMonoid R] in
theorem mapped_content (hw : LinearGrowth W deg' 0) (hf : GoodPrimes f)
    (hi : Function.Injective f) (he : ∀ a, deg' (f a) = deg a)
    (hn : minor v σ ≠ 0) (hs : ∀ i, σ i ∈ s) :
    deg' (content (mapped f v) s) = deg (content v s) := by
  have hc : Associated (content (mapped f v) s) (f (content v s)) := by
    unfold content
    rw [show minor (mapped f v) = (fun τ => f (minor v τ)) from funext (map_minor f v)]
    exact hf.content _ _ hi ⟨σ,mem_labels.mpr hs,hn⟩
  have hne : f (content v s) ≠ 0 :=
    fun h => content_ne hs hn (hi (h.trans (map_zero f).symm))
  exact (deg_associated hw hne hc.symm).symm.trans (he _)

set_option maxHeartbeats 900000 in
theorem band_cut (hv : LinearGrowth V deg d) (hw : LinearGrowth W deg' 0)
    (hf : GoodPrimes f) (hi : Function.Injective f) (he : ∀ a, deg' (f a) = deg a)
    (hn : ∃ σ, minor v σ ≠ 0) (w : κ → ℕ) :
    ∀ᶠ n in atTop, delta d (countCols V w v Finset.univ) n =
      countCols W w (mapped f v) Finset.univ (d+n) := by
  classical
  obtain ⟨σ,hm⟩ := exists_tight deg w hn
  have hm' := hm.map hi he
  let A := Finset.univ.image σ
  have h (s : Finset κ) : ∀ᶠ n in atTop, delta d (countCols V w v (A ∪ s)) n =
      countCols W w (mapped f v) (A ∪ s) (d+n) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.union_empty]
      apply Eventually.of_forall
      intro n
      have h1 : delta d (countCols V w v A) n = _ := basis_delta hv hm.ne w n
      have h2 : countCols W w (mapped f v) A (d+n) = _ := basis_delta hw hm'.ne w (d+n)
      rw [h1,h2]
      exact Finset.sum_congr rfl fun i _ => by omega
    | @insert j s _ ih =>
      have hs (i) : σ i ∈ A ∪ s :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have h1 := add_column hv hm hs j
      have h2 := add_column hw hm' hs j
      rw [mapped_content hw hf hi he hm.ne hs,
          mapped_content hw hf hi he hm.ne (fun i => Finset.mem_insert_of_mem (hs i))] at h2
      rw [Finset.union_insert]
      filter_upwards [h1,shift_event h2 d,ih] with n h1n h2n hin
      rw [map_sub,Pi.sub_apply] at h1n
      rw [delta_zero,Pi.sub_apply] at h2n
      omega
  simpa only [show A ∪ Finset.univ = Finset.univ by ext; simp] using h Finset.univ

end Kap15.Section

namespace Kap15.Line
open Hilbert Section Filter
open scoped Pointwise
variable {F E : Type} [Field F] [Field E] [Algebra F E]
    {b : Fin 16 → F} {x y : Fin 15 → E}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 900000 in
theorem weighted_cut [NeZero (2 : E)] (hb : Aniso b) (h : OnLine b x y)
    {v : κ → ι → Poly14 F} (hn : ∃ σ, minor v σ ≠ 0) (w : κ → ℕ) :
    ∀ᶠ n in atTop, delta 13 (countCols (pieces F Finset.univ) w v Finset.univ) n =
      countCols (Single.coord E) w (mapped (restrict F (front x) (front y)) v)
        Finset.univ (13+n) := by
  let _ : NormalizedGCDMonoid (Poly14 F) := Classical.arbitrary _
  let _ : NormalizedGCDMonoid (Polynomial E) := Classical.arbitrary _
  have hd := independent (h.infinity (diag_ne hb))
  exact band_cut (Multi.poly F (by simp)) (Single.poly E) (good hb h)
    (restrict_inj _ _ hd) (degree_restrict _ _ hd) hn w

end Kap15.Line
#print axioms Kap15.Line.weighted_cut
