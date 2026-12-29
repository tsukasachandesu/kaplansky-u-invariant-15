import MotionAxes

/-!
# Global regularity of a displaced matrix on a quadric

The equations B(u,-) cover the punctured cone. For any simultaneous
relation modulo the row span, one nonzero parameter polynomial suffices
to put a power of every original coordinate times the relation back
into the span.
-/
noncomputable section
namespace Kap15.Moving
open MvPolynomial QuadraticMap
variable {F A σ τ ι κ : Type} [CommRing F] [CommRing A]
    [Algebra F A] [Fintype κ]

def rowIdeal (g : κ → ι → A) (b : ι → A) : Ideal A :=
  (Submodule.span A (Set.range g)).comap (LinearMap.toSpanSingleton A _ b)

theorem mem_rowIdeal {g : κ → ι → A} {b : ι → A} {z : A} :
    z ∈ rowIdeal g b ↔ ∃ v : κ → A, ∀ i, z * b i = ∑ j, g j i * v j := by
  change z • b ∈ Submodule.span A (Set.range g) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro v
  rw [funext_iff]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm (v _),eq_comm]

variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {a : σ → F} {u e : τ → σ → F}

theorem every_chart {L : List τ} (hl : L.Nodup) (ha : ∀ i, i ∈ L) (k : τ) :
    ∃ l r, k ∉ l ∧ k ∉ r ∧ L = l ++ k::r := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem (ha k)
  have he := (List.nodup_cons.mp (List.nodup_middle.mp hl)).1
  exact ⟨l,r,fun h => he (List.mem_append_left _ h),fun h => he (List.mem_append_right _ h),rfl⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial
set_option maxHeartbeats 1100000 in
theorem general_cut [Fintype ι] (hu : ∀ i, diagonal a F (u i) = 0)
    (he : ∀ i, polar (diagonal a F) (u i) (e i) = 1)
    (hf : FullAxes a u) {L : List τ} (hl : L.Nodup) (ha : ∀ i, i ∈ L)
    {x : σ → A} (hx : diagonal a A x = 0) {h : A} (hh : SplitMul F h)
    {d : κ → ℕ} (g : κ → ι → MvPolynomial σ F) (hg : ∀ j i, (g j i).IsHomogeneous (d j))
    (b : ι → Params τ σ A) (v : κ → Params τ σ A)
    (hv : ∀ i, C h * b i = ∑ j, aeval (rotated a u e L x) (g j i) * v j) :
    ∃ r : Params τ σ F, origin τ σ F r = 1 ∧ ∀ i, ∃ (n : ℕ) (s : κ → Params τ σ A),
      ∀ j, (r • (C (x i) : Params τ σ A)) ^ n * b j =
        ∑ m, aeval (rotated a u e L x) (g m j) * s m := by
  let M := fun j i => aeval (rotated a u e L x) (g j i)
  let B := (rowIdeal M b).radical
  have hs (k : τ) : ∃ r, coord a (u k) (rotated a u e r x) ∈ B := by
    obtain ⟨l,r,h₁,h₂,hL⟩ := every_chart hl ha k
    rw [hL] at hv
    obtain ⟨n,t,ht⟩ := block_saturation hu he hx hh g hg h₁ h₂ b v hv
    refine ⟨r,n,mem_rowIdeal.mpr ⟨t,?_⟩⟩
    unfold M
    rw [hL]
    exact ht
  choose ends hend using hs
  obtain ⟨r,hr,hr'⟩ := patch_axes a u e hf x ends B hend
  refine ⟨r,hr,fun i => ?_⟩
  obtain ⟨n,hn⟩ := hr' i
  exact ⟨n,mem_rowIdeal.mp hn⟩

#print axioms general_cut
end Kap15.Moving
end

