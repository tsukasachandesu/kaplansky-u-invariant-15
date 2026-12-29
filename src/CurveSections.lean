import CurveGrowth

/-!
# A linear Hilbert function misses some pairs of ratios

If all pairs of elements of the ground field occurred as ratios of
three fixed sections, all bihomogeneous monomials would be independent.
-/

namespace Kap15.Curve
open Polynomial Module
variable {E L : Type} [Field E] [Field L] [Algebra E L] {V : Submodule E L} {r N k : ℕ}

theorem coeff_unique [Infinite E] (c : Fin (k+1) → E)
    (h : ∀ u : E, (∑ i, c i * u ^ (i : ℕ)) = 0) : ∀ i, c i = 0 := by
  have hp : (∑ i, C (c i) * X^(i : ℕ)) = 0 := by
    apply Polynomial.funext
    intro u
    simpa [eval_finsetSum] using h u
  intro i
  have e := congrArg (fun p : E[X] => p.coeff i) hp
  simpa [finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using e

theorem two_coeff_unique [Infinite E] (c : Fin (k+1) × Fin (k+1) → E)
    (h : ∀ u v : E, (∑ i, c i * (u ^ (i.1 : ℕ) * v ^ (i.2 : ℕ))) = 0) :
    ∀ i, c i = 0 := by
  have hv (v : E) (i : Fin (k+1)) : ∑ j : Fin (k+1), c (i,j) * v ^ (j : ℕ) = 0 := by
    refine coeff_unique (fun l => ∑ j : Fin (k+1), c (l,j) * v ^ (j : ℕ)) ?_ i
    intro u
    rw [←h u v,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rintro ⟨i,j⟩
  exact coeff_unique (fun l => c (i,l)) (fun v => hv v i) j

theorem Growth.bound (hg : Growth V r N) (m : ℕ) (hm : N ≤ m) :
    finrank E (V^m : Submodule E L) ≤ finrank E (V^N : Submodule E L) + m * r := by
  induction m, hm using Nat.le_induction with
  | base => omega
  | succ n hn ih => rw [hg n hn,Nat.succ_mul];omega

theorem Growth.small (hg : Growth V r N) :
    ∃ k : ℕ, finrank E (V^(k+k) : Submodule E L) < (k+1)*(k+1) := by
  let d := finrank E (V^N : Submodule E L)
  let k := N + d + 2*r + 1
  have hN : N ≤ k := by unfold k;omega
  have hd : d ≤ k := by unfold k;omega
  have hr : r+r ≤ k := by unfold k;omega
  refine ⟨k,lt_of_le_of_lt (hg.bound (k+k) (by omega)) ?_⟩
  change d + (k+k)*r < _
  nlinarith [Nat.mul_le_mul_left k hr]

noncomputable def monoSection (a b : V) (i : Fin (k+1)) : (V^k : Submodule E L) :=
  ⟨b.val^(i : ℕ) * a.val^(k-(i : ℕ)),by
    have h := pow_product (V.pow_mem_pow b.property i.val) (V.pow_mem_pow a.property (k-i.val))
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at h
    exact h⟩

noncomputable def biSection (a b c : V) (i : Fin (k+1) × Fin (k+1)) :
    (V^(k+k) : Submodule E L) :=
  ⟨(monoSection a b i.1).val * (monoSection a c i.2).val,
    pow_product (monoSection a b i.1).property (monoSection a c i.2).property⟩

theorem Axis.lift_mono (s : Axis V) (a b : V) (i : Fin (k+1)) :
    s.lift k (monoSection a b i) =
      s.linear b ^ i.val * s.linear a ^ (k-i.val) := by
  apply Subtype.ext
  change b.val^i.val * a.val^(k-i.val) / s.val^k =
    (b.val/s.val)^i.val * (a.val/s.val)^(k-i.val)
  rw [div_pow,div_pow,div_mul_div_comm,←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]

theorem Axis.lift_bi (s : Axis V) (a b c : V) (i : Fin (k+1) × Fin (k+1)) :
    s.lift (k+k) (biSection a b c i) =
      s.lift k (monoSection a b i.1) * s.lift k (monoSection a c i.2) := by
  apply Subtype.ext
  let x := (monoSection a b i.1).val
  let y := (monoSection a c i.2).val
  change x*y / s.val^(k+k) = (x/s.val^k)*(y/s.val^k)
  rw [pow_add,div_mul_div_comm]

end Kap15.Curve
