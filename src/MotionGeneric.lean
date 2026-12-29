import MotionCover

/-! Passage to the field of the motion parameters. -/
noncomputable section
namespace Kap15.Moving

variable {A B ι κ σ : Type} [CommRing A] [CommRing B]

def RegularOffOrigin (x : σ → A) (h : A) (g : κ → ι → A) : Prop :=
  ∀ b, h ∈ rowIdeal g b → ∀ i, x i ∈ (rowIdeal g b).radical

theorem regularOff_local [Fintype κ] [Fintype ι] [Algebra A B]
    (S : Submonoid A) [IsLocalization S B] {h : A} {g : κ → ι → A} {x : σ → A}
    (hh : ∀ b, h ∈ rowIdeal g b →
      ∀ i, ∃ s : S, (s : A) * x i ∈ (rowIdeal g b).radical) :
    RegularOffOrigin (algebraMap A B ∘ x) (algebraMap A B h)
      (fun j i => algebraMap A B (g j i)) := by
  intro b hb i
  obtain ⟨t,he⟩ := mem_rowIdeal.mp hb
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples_of_finite S b
  have hu (j) : ∃ u, algebraMap A B u = algebraMap A B (c:A) * b j := by
    rw [← Algebra.smul_def]
    exact hc j
  choose u hu using hu
  have eq (j) : algebraMap A B (h * u j) = ∑ k,
      algebraMap A B (g k j) * (algebraMap A B (c:A) * t k) := by
    rw [map_mul,hu,mul_left_comm,he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  obtain ⟨d,v,hv⟩ := clear_rows S g (fun j => h * u j) _ eq
  obtain ⟨s,n,hn⟩ := hh (fun j => (d:A) * u j)
    (mem_rowIdeal.mpr ⟨v,fun j => (mul_left_comm _ _ _).trans (hv j)⟩) i
  obtain ⟨w,hw⟩ := mem_rowIdeal.mp hn
  let a := algebraMap A B (((s^n * d)*c:S):A)
  have ha : IsUnit a := IsLocalization.map_units B ((s^n*d)*c)
  obtain ⟨r,hr⟩ := ha.exists_right_inv
  refine ⟨n,mem_rowIdeal.mpr ⟨fun k => r * algebraMap A B (w k),fun j => ?_⟩⟩
  have hi : a * (algebraMap A B (x i) ^ n * b j) =
      ∑ k, algebraMap A B (g k j) * algebraMap A B (w k) := by
    have hm := congrArg (algebraMap A B) (hw j)
    simp only [map_mul,map_pow,hu,map_sum,mul_pow] at hm
    unfold a
    simp only [Submonoid.coe_mul,SubmonoidClass.coe_pow,map_mul,map_pow]
    rw [← hm]
    ring
  apply ha.mul_right_inj.mp
  rw [Function.comp_apply,hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm a,←mul_assoc a,hr,one_mul]

open MvPolynomial QuadraticMap
open scoped nonZeroDivisors
variable {F τ : Type} [Field F] [Algebra F A] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype ι] [Fintype κ]
    {a : σ → F} {u e : τ → σ → F}

attribute [local instance] MvPolynomial.algebraMvPolynomial

abbrev denominators (τ σ F A : Type) [Field F] [CommRing A] [Algebra F A] :=
  (Params τ σ F)⁰.map (algebraMap (Params τ σ F) (Params τ σ A))

set_option maxHeartbeats 900000 in
theorem generic_cut [Algebra (Params τ σ A) B] [IsLocalization (denominators τ σ F A) B]
    (hu : ∀ i, diagonal a F (u i) = 0)
    (he : ∀ i, polar (diagonal a F) (u i) (e i) = 1)
    (hf : FullAxes a u) {L : List τ} (hl : L.Nodup) (ha : ∀ i, i ∈ L)
    {x : σ → A} (hx : diagonal a A x = 0) {h : A} (hh : SplitMul F h)
    {d : κ → ℕ} (g : κ → ι → MvPolynomial σ F) (hg : ∀ j i, (g j i).IsHomogeneous (d j)) :
    RegularOffOrigin (algebraMap (Params τ σ A) B ∘ fun i => C (x i))
      (algebraMap (Params τ σ A) B (C h)) (fun j i =>
        algebraMap (Params τ σ A) B (aeval (rotated a u e L x) (g j i))) := by
  apply regularOff_local (denominators τ σ F A)
  intro b hb i
  obtain ⟨v,hv⟩ := mem_rowIdeal.mp hb
  obtain ⟨r,hr,hr'⟩ := general_cut hu he hf hl ha hx hh g hg b v hv
  have hne : r ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hr
    exact zero_ne_one hr
  obtain ⟨n,s,hs⟩ := hr' i
  refine ⟨⟨_,r,mem_nonZeroDivisors_of_ne_zero hne,rfl⟩,n,mem_rowIdeal.mpr ⟨s,?_⟩⟩
  simpa only [Algebra.smul_def] using hs

#print axioms generic_cut
end Kap15.Moving
end

