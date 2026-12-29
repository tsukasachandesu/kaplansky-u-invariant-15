import MotionInsert

/-! A simultaneous family of chart-wise saturation identities, one for
each independent block of a polynomial orthogonal change of coordinates. -/
noncomputable section
namespace Kap15.Moving
open MvPolynomial QuadraticMap
variable {F A σ τ ι κ : Type} [CommRing F] [CommRing A] [Algebra F A]
    [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    {a : σ → F} {u e : τ → σ → F}

theorem rotated_null (hu : ∀ i, diagonal a F (u i) = 0)
    (he : ∀ i, polar (diagonal a F) (u i) (e i) = 1)
    {x : σ → A} (hx : diagonal a A x = 0) (l : List τ) :
    diagonal a (Params τ σ A) (rotated a u e l x) = 0 := by
  rw [rotated,turn_null a u e _ _ _ hu he]
  let j := IsScalarTower.toAlgHom F A (Params τ σ A)
  exact (diagonal_map a j x).symm.trans (by rw [hx,map_zero])

attribute [local instance] MvPolynomial.algebraMvPolynomial

set_option maxHeartbeats 1500000 in
theorem block_saturation [Fintype ι] [Fintype κ] (hu : ∀ i, diagonal a F (u i) = 0)
    (he : ∀ i, polar (diagonal a F) (u i) (e i) = 1)
    {x : σ → A} (hx : diagonal a A x = 0) {h : A} (hh : SplitMul F h)
    {d : κ → ℕ} (g : κ → ι → MvPolynomial σ F) (hg : ∀ j i, (g j i).IsHomogeneous (d j))
    {k : τ} {l r : List τ} (hl : k ∉ l) (hr : k ∉ r)
    (b : ι → Params τ σ A) (v : κ → Params τ σ A)
    (hv : ∀ i, C h * b i = ∑ j, aeval (rotated a u e (l ++ k::r) x) (g j i) * v j) :
    ∃ (N : ℕ) (s : κ → Params τ σ A), ∀ i,
      (coord a (u k) (rotated a u e r x)) ^ N * b i =
        ∑ j, aeval (rotated a u e (l ++ k::r) x) (g j i) * s j := by
  let T := Params τ σ A
  let j := replace (F := F) (A := A) (σ := σ) k
  let w := rotated a u e (l ++ k::r) x
  let z := rotated a u e r x
  have hmap (p : MvPolynomial σ F) : j (aeval w p) =
      aeval (afterChart a u e (knobs F) l k z) p := by
    rw [comp_aeval_apply]
    change aeval (j ∘ w) p = _
    rw [show j ∘ w = afterChart a u e (knobs F) l k z from replace_word a u e hl hr x]
  have hv' (i) : C (C h) * j (b i) = ∑ m,
      aeval (afterChart a u e (knobs F) l k z) (g m i) * j (v m) := by
    have hrow : j (C h * b i) = j (∑ m, aeval w (g m i) * v m) := congrArg j (hv i)
    rw [map_mul,show j (C h) = C (C h) from replace_C (F := F) (σ := σ) k h,map_sum] at hrow
    simpa only [map_mul,hmap] using hrow
  obtain ⟨n,s,hs⟩ := after_clear a u e (knobs F) l k (rotated_null hu he hx r)
    hh.poly g hg (j ∘ b) (j ∘ v) hv'
  let Q := aeval (R := Params τ σ A) (knobs A k : σ → Params τ σ A)
  have hQ (p : T) : Q (j p) = p := restore k p
  refine ⟨n,fun i => Q (s i),fun i => ?_⟩
  have hn : Q (C (coord a (u k) z) ^ n * j (b i)) =
      Q (∑ m, j (aeval w (g m i)) * s m) := congrArg Q (by simp only [hmap]; exact hs i)
  rw [map_mul,map_pow,show Q (C (coord a (u k) z)) = coord a (u k) z by unfold Q;rw [aeval_C];rfl,
    hQ,map_sum] at hn
  simp only [map_mul,hQ] at hn
  exact hn

#print axioms block_saturation
end Kap15.Moving
end

