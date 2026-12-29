import PrimeChart

/-! A parity assertion for coordinates implies the same assertion for prime quotients. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {f g u : Seq} {k : ℕ}

theorem EvenSection.shift (h : EvenSection k f) (j : ℕ) :
    EvenSection k (fun n => f (n+j)) := by
  filter_upwards [shift_event h j] with n hn
  unfold value
  rw [show (fun i => f (n+i+j)) = fun i => f (j+n+i) by ext; congr 1; omega]
  exact hn

theorem EvenSection.unshift (j : ℕ) (h : EvenSection k (fun n => f (n+j))) :
    EvenSection k f := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N+j,fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show j ≤ n by omega)
  unfold value
  rw [show (fun r => f (i+j+r)) = fun r => f (i+r+j) by ext; congr 1; omega]
  exact hN _ (by omega)

theorem EvenSection.zero_tail (h : ∀ᶠ n in atTop, f n = 0) (k : ℕ) :
    EvenSection k f := by
  have he : EvenSection k 0 := by
    exact Eventually.of_forall fun _ => by change _ ∣ tau k 0; rw [map_zero]; exact dvd_zero _
  exact he.congr (h.mono fun _ e => e.symm)

theorem smaller_tail (j : ℕ) (he : ∀ n, f (n+j) = g (n+j) + u n)
    (hf : TailDeg k f) (hu : TailDeg k u) : TailDeg k g := by
  have h := ((tail_iff.mp hf).shift_sum j).sub (tail_iff.mp hu)
  rw [sub_zero] at h
  apply tail_iff.mpr
  apply Lead.of_shift j
  exact h.congr fun n => by rw [Pi.sub_apply,he,add_sub_cancel_right,Nat.add_comm n]

theorem parity_pieces (j : ℕ) (he : ∀ n, f (n+j) = g (n+j) + u n)
    (hg : EvenSection k g) (hu : EvenSection k u) : EvenSection k f :=
  EvenSection.unshift j (((hg.shift j).add hu).congr (Eventually.of_forall fun n => (he n).symm))

variable {F T : Type} [Field F] [Field T] [Algebra F T]
    {V : Submodule F T} {I : ℕ → Submodule F T}
    {m : ℕ} {a : Fin m → F} {x : Fin m → T}

def primeGrowth (V : Submodule F T) (I : ℕ → Submodule F T) : Seq :=
  fun n => growth V n - dim (I n)

theorem PrimeLayers.parity (h : PrimeLayers (space F x) I)
    (hg : GrowthParity k a)
    (hq : ∑ i, algebraMap F T (a i) * x i ^ 2 ∈ I 2)
    (hu : TailDeg (k+1) u) (hb : ∀ n, primeGrowth (space F x) I n ≤ u n) :
    TailDeg (k+1) (primeGrowth (space F x) I) ∧ EvenSection k (primeGrowth (space F x) I) := by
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
    exact ⟨hu'.mono (Nat.zero_le _),EvenSection.zero_tail he _⟩

end Kap15.Hilbert
