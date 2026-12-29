import PrimeCyclic
import PrimeParity

/-!
# Parity for a graded quotient annihilated by a quadric

A prime layer is realized over a field, so it is enough to check the
congruence for the filtered coordinate spaces of points over fields.
-/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F T : Type} [Field F] [Field T] [Algebra F T]
    {V U : Submodule F T} {Z : ℕ → Submodule F T}
    {k m : ℕ} {a : Fin m → F} {x : Fin m → T}

def quotientDim (V U : Submodule F T) (Z : ℕ → Submodule F T) : Seq :=
  fun n => dim (V^n * U) - dim (Z n)

theorem quotient_piece (hv : V.FG) (hu : U.FG) (hz : Coherent V Z)
    (hle : ∀ n, Z n ≤ V^n*U) {j : ℕ} {z : T} (hm : z ∈ V^j*U) (hn : z ∉ Z j) :
    ∃ Y : ℕ → Submodule F T, Coherent V Y ∧ (∀ n, Y n ≤ V^n*U) ∧ Z < Y ∧
      ∀ n, quotientDim V U Z (n+j) =
        quotientDim V U Y (n+j) + primeGrowth V (annihilates V Z j z) n := by
  let X := fun n => V^n
  let f := LinearMap.mul T T z
  let Y := Z ⊔ shifted X f j
  have sy : shifted X f j ≤ (fun n => V^n * U) := by
    apply (shifted_le_iff f j).mpr
    intro n r hr
    change z*r ∈ V^(n+j) * U
    rw [mul_comm z,pow_add,mul_assoc]
    exact Submodule.mul_mem_mul hr hm
  have hne : ¬Y ≤ Z := by
    intro h
    have h' := (shifted_le_iff f j).mp (sup_le_iff.mp h).2 0 1
    have hi : (1:T) ∈ X 0 := by simp [X]
    exact hn (by simpa [f] using h' hi)
  refine ⟨Y,hz.sup ((coherent_algebra V).shifted f j),sup_le hle sy,⟨le_sup_left,hne⟩,?_⟩
  intro n
  have e : ∀ r ∈ V^n, (f.restrictScalars F) r ∈ Z (n+j) ↔ r ∈ annihilates V Z j z n := by
    intro r hr
    change z*r ∈ Z (n+j) ↔ _
    rw [mul_comm z,in_ann,and_iff_right hr]
  have h := image_quotient _ (hv.pow n) (((hv.pow _).mul hu).of_le (hle (n+j))) inf_le_left e
  simp only [quotientDim,primeGrowth,growth,annihilates,Y,X,Pi.sup_apply,shifted_apply]
  omega

theorem quad_in_ann {j : ℕ} {z : T}
    (hq : ∀ n u, u ∈ space F x ^ n * U →
      (∑ i, algebraMap F T (a i) * x i ^ 2) * u ∈ Z (n+2))
    (hz : z ∈ space F x ^ j * U) :
    ∑ i, algebraMap F T (a i) * x i ^ 2 ∈ annihilates (space F x) Z j z 2 := by
  apply in_ann.mpr
  constructor
  · refine sum_mem fun i _ => ?_
    rw [←Algebra.smul_def]
    exact Submodule.smul_mem _ _
      (Submodule.pow_mem_pow (space F x) (subset_span ⟨i,rfl⟩) 2)
  · rw [Nat.add_comm]
    exact hq j z hz

set_option maxHeartbeats 1200000 in
theorem parity_quotient
    (h : GrowthParity k a) (hu : U.FG) (hz : Coherent (space F x) Z)
    (hle : ∀ n, Z n ≤ space F x ^ n * U)
    (hq : ∀ n u, u ∈ space F x ^ n * U →
      (∑ i, algebraMap F T (a i) * x i ^ 2) * u ∈ Z (n+2))
    (hd : TailDeg (k+1) (fun n => dim (space F x ^ n * U) - dim (Z n))) :
    EvenSection k (fun n => dim (space F x ^ n * U) - dim (Z n)) := by
  let V := space F x
  let q := ∑ i, algebraMap F T (a i) * x i ^ 2
  let P := fun Y : ℕ → Submodule F T =>
    (∀ n u, u ∈ V^n * U → q*u ∈ Y (n+2)) → TailDeg (k+1) (quotientDim V U Y) →
      EvenSection k (quotientDim V U Y)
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
    obtain ⟨hu',he'⟩ := hp.parity h (quad_in_ann hq' hm) hf hb
    apply parity_pieces j he _ he'
    exact ih Y hy hle' hlt (fun n u hm => hlt.le _ (hq' n u hm)) (smaller_tail j he hd' hu')
  · push Not at bad
    apply EvenSection.zero_tail
    apply Eventually.of_forall
    intro n
    unfold quotientDim
    rw [le_antisymm (ha n) (fun _ hm => bad n _ hm)]
    exact sub_self _

#print axioms parity_quotient
end Kap15.Hilbert
