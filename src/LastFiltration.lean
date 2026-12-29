import PrimeFiltration
import GeneralDegree

/-! Even last differences pass through the prime filtration. This is
weaker than a higher tau congruence, and still works on an isotropic
quadric when its Witt index does not exceed the dimension tested. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {f g u : Seq} {k : ℕ}

def EvenLast (k : ℕ) (f : Seq) : Prop := ∃ r, Lead k f r ∧ 2 ∣ r

theorem EvenLast.pieces (j : ℕ) (he : ∀ n, f (n+j) = g (n+j) + u n)
    (hg : EvenLast k g) (hu : EvenLast k u) : EvenLast k f := by
  obtain ⟨a,ha,he₁⟩ := hg
  obtain ⟨b,hb,he₂⟩ := hu
  exact ⟨a+b,Lead.of_shift j (((ha.shift j).add hb).congr (fun n => by
    rw [Pi.add_apply,Nat.add_comm j n,he])),dvd_add he₁ he₂⟩

variable {F T : Type} [Field F] [Field T] [Algebra F T]
    {V : Submodule F T} {I : ℕ → Submodule F T}
    {m : ℕ} {a : Fin m → F} {x : Fin m → T}

def TopParity (k : ℕ) (a : Fin m → F) : Prop :=
  ∀ (L : Type) [Field L] [Algebra F L] (x : Fin m → L),
    (∑ i, algebraMap F L (a i) * x i ^ 2) = 0 →
    TailDeg (k+1) (growth (space F x)) → EvenLast k (growth (space F x))

theorem TopParity.curves [CharZero F] (hm : 4 ≤ m) (ha : ∀ i, a i ≠ 0)
    (h : Curve.General.PlaneParity a) : TopParity 1 a := by
  intro L iL jL z hz hd
  obtain ⟨e,he⟩ := hd.exists_lead
  have hpos := hd.poly.nonneg (Eventually.of_forall (fun _ => Int.natCast_nonneg _)) 1
  obtain ⟨i,hi,hp⟩ := (he.and hpos).exists
  have h0 : 0 ≤ e := hi ▸ hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hh : Curve.Growth (Curve.General.coords F z) e.toNat N := by
    intro n hn
    have hh := hN n hn
    change (↑(finrank F ((space F z)^(n+1) : Submodule F L)) : ℤ) -
      ↑(finrank F ((space F z)^n : Submodule F L)) = e at hh
    change finrank F ((space F z)^(n+1) : Submodule F L) =
      finrank F ((space F z)^n : Submodule F L) + e.toNat
    omega
  have hn := Curve.General.curve_degree hm ha h hz hh
  exact ⟨e,he,by omega⟩

theorem PrimeLayers.last (h : PrimeLayers (space F x) I)
    (hg : TopParity k a)
    (hq : ∑ i, algebraMap F T (a i) * x i ^ 2 ∈ I 2)
    (hu : TailDeg (k+1) u) (hb : ∀ n, primeGrowth (space F x) I n ≤ u n) :
    TailDeg (k+1) (primeGrowth (space F x) I) ∧ EvenLast k (primeGrowth (space F x) I) := by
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
    have hv : sectionDim (space F z) 1 = growth (space F z) := by
      funext n
      rw [sectionDim,mul_one];rfl
    rw [hv] at hd ⊢
    exact ⟨hd,hg E z he hd⟩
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
    exact ⟨hu'.mono (Nat.zero_le _),0,tail_iff.mp (hu'.mono (Nat.zero_le _)),dvd_zero _⟩

variable {U : Submodule F T} {Z : ℕ → Submodule F T}

set_option maxHeartbeats 1200000 in
theorem last_quotient
    (h : TopParity k a) (hu : U.FG) (hz : Coherent (space F x) Z)
    (hle : ∀ n, Z n ≤ space F x ^ n * U)
    (hq : ∀ n u, u ∈ space F x ^ n * U →
      (∑ i, algebraMap F T (a i) * x i ^ 2) * u ∈ Z (n+2))
    (hd : TailDeg (k+1) (fun n => dim (space F x ^ n * U) - dim (Z n))) :
    EvenLast k (fun n => dim (space F x ^ n * U) - dim (Z n)) := by
  let V := space F x
  let q := ∑ i, algebraMap F T (a i) * x i ^ 2
  let P := fun Y : ℕ → Submodule F T =>
    (∀ n u, u ∈ V^n * U → q*u ∈ Y (n+2)) → TailDeg (k+1) (quotientDim V U Y) →
      EvenLast k (quotientDim V U Y)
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
    obtain ⟨hu',he'⟩ := hp.last h (quad_in_ann hq' hm) hf hb
    apply EvenLast.pieces j he _ he'
    exact ih Y hy hle' hlt (fun n u hm => hlt.le _ (hq' n u hm)) (smaller_tail j he hd' hu')
  · push Not at bad
    refine ⟨0,tail_iff.mp (TailDeg.mono (d:=0) ?_ (Nat.zero_le _)),dvd_zero _⟩
    apply tail_iff.mpr
    apply Eventually.of_forall
    intro n
    change dim (V^n * U) - dim (A n) = 0
    rw [le_antisymm (ha n) (fun _ hm => bad n _ hm)]
    exact sub_self _

end Kap15.Hilbert
end
#print axioms Kap15.Hilbert.TopParity.curves
#print axioms Kap15.Hilbert.last_quotient
