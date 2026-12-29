import PrimeFiltration
import WeakParity

/-! The prime filtration argument also works with one fewer factor of two.
Based on PrimeParity and PrimeFiltration from this proof. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {f g u : Seq} {k : ℕ}

theorem WeakSection.even_double (h : WeakSection k f) : EvenSection k ((2 : ℤ) • f) := by
  filter_upwards [h] with n hn
  unfold value
  change (2:ℤ)^(k+1) ∣ tau k ((2:ℤ) • (fun i => f (n+i)))
  rw [map_smul,smul_eq_mul,pow_succ']
  exact mul_dvd_mul_left _ hn

theorem WeakSection.of_even_double (h : EvenSection k ((2 : ℤ) • f)) : WeakSection k f := by
  filter_upwards [h] with n hn
  change (2:ℤ)^(k+1) ∣ tau k ((2:ℤ) • (fun i => f (n+i))) at hn
  rw [map_smul,smul_eq_mul,pow_succ'] at hn
  exact (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp hn

theorem WeakSection.zero_tail (h : ∀ᶠ n in atTop, f n = 0) (k : ℕ) :
    WeakSection k f := by
  apply WeakSection.of_even_double
  apply EvenSection.zero_tail
  filter_upwards [h] with i hi
  simp [hi]

theorem weak_pieces (j : ℕ) (he : ∀ n, f (n+j) = g (n+j) + u n)
    (hg : WeakSection k g) (hu : WeakSection k u) : WeakSection k f := by
  apply WeakSection.of_even_double
  apply parity_pieces j _ hg.even_double hu.even_double
  intro n
  simp [he, mul_add]

variable {F T : Type} [Field F] [Field T] [Algebra F T]
    {V : Submodule F T} {I : ℕ → Submodule F T}
    {m : ℕ} {a : Fin m → F} {x : Fin m → T}


theorem PrimeLayers.weak (h : PrimeLayers (space F x) I)
    (hg : WeakParity k a)
    (hq : ∑ i, algebraMap F T (a i) * x i ^ 2 ∈ I 2)
    (hu : TailDeg (k+1) u) (hb : ∀ n, primeGrowth (space F x) I n ≤ u n) :
    TailDeg (k+1) (primeGrowth (space F x) I) ∧ WeakSection k (primeGrowth (space F x) I) := by
  by_cases hj : ∃ j, x j ∉ I 1
  · obtain ⟨j,hj⟩ := hj
    obtain ⟨E,_,_,z,hz,he,hr⟩ := h.realize hj hq
    have e : sectionDim (space F z) 1 = primeGrowth (space F x) I := by
      funext n
      rw [sectionDim,mul_one]
      exact hr n
    have hd : TailDeg (k+1) (sectionDim (space F z) 1) := by
      apply tail_iff.mpr
      apply Lead.of_zero_bound (section_poly (space_fg z) finite_one) u (tail_iff.mp hu)
        (fun _ => Int.natCast_nonneg _)
      rw [e]
      exact Eventually.of_forall hb
    rw [←e]
    exact ⟨hd,hg E z hz he 1 finite_one hd⟩
  · push Not at hj
    have h1 : space F x ≤ I 1 := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hj i)
    have he : ∀ᶠ n in atTop, primeGrowth (space F x) I n = 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hn
      have e : I (i+1) = (space F x)^(i+1) := by
        apply le_antisymm (h.le _)
        rw [pow_succ,Nat.add_comm i 1]
        exact (show (space F x)^i * space F x ≤ (space F x)^i * I 1 from
          Submodule.smul_mono le_rfl h1).trans (h.coh.pow 1 i)
      rw [primeGrowth,growth,e,sub_self]
    have hu' : TailDeg 0 (primeGrowth (space F x) I) := tail_iff.mpr he
    exact ⟨hu'.mono (Nat.zero_le _),WeakSection.zero_tail he _⟩


variable {Z : ℕ → Submodule F T} {U : Submodule F T}

set_option maxHeartbeats 1200000 in
theorem weak_quotient
    (h : WeakParity k a) (hu : U.FG) (hz : Coherent (space F x) Z)
    (hle : ∀ n, Z n ≤ space F x ^ n * U)
    (hq : ∀ n u, u ∈ space F x ^ n * U →
      (∑ i, algebraMap F T (a i) * x i ^ 2) * u ∈ Z (n+2))
    (hd : TailDeg (k+1) (fun n => dim (space F x ^ n * U) - dim (Z n))) :
    WeakSection k (fun n => dim (space F x ^ n * U) - dim (Z n)) := by
  let V := space F x
  let q := ∑ i, algebraMap F T (a i) * x i ^ 2
  let P := fun Y : ℕ → Submodule F T =>
    (∀ n u, u ∈ V^n * U → q*u ∈ Y (n+2)) → TailDeg (k+1) (quotientDim V U Y) →
      WeakSection k (quotientDim V U Y)
  have hv : V.FG := space_fg _
  suffices hp : P Z from hp hq hd
  apply seq_induction hv hu P _ hz hle
  intro A hA ha ih hq' hd'
  by_cases bad : ∃ j, ∃ z ∈ V^j * U, z ∉ A j
  · obtain ⟨j,z,hm,hn,hp⟩ := extract_prime hv hA bad
    obtain ⟨Y,hy,hle',hlt,he⟩ := quotient_piece hv hu hA ha hm hn
    have hf : TailDeg (k+1) (fun n => quotientDim V U A (n+j)) :=
      tail_iff.mpr ((tail_iff.mp hd').shift_sum j)
    have hb (n) : primeGrowth V (annihilates V A j z) n ≤ quotientDim V U A (n+j) := by
      have hnon : 0 ≤ quotientDim V U Y (n+j) :=
        sub_nonneg.mpr (dim_le (hle' _) ((hv.pow _).mul hu))
      rw [he]
      exact le_add_of_nonneg_left hnon
    obtain ⟨hu',he'⟩ := hp.weak h (quad_in_ann hq' hm) hf hb
    apply weak_pieces j he _ he'
    exact ih Y hy hle' hlt (fun n u hm => hlt.le _ (hq' n u hm)) (smaller_tail j he hd' hu')
  · push Not at bad
    apply WeakSection.zero_tail
    apply Eventually.of_forall
    intro n
    unfold quotientDim
    rw [le_antisymm (ha n) (fun _ hm => bad n _ hm)]
    exact sub_self _

#print axioms weak_quotient
end Kap15.Hilbert
