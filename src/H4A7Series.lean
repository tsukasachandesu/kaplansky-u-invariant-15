import H4Work06ToddSum
import H4VirtualTangent

/-! # A7　ファイバー積の仮想 Whitney 公式から分母を消す
作用素の環は非可換でよい。底と第一因子の Segre 作用の交換だけを使う。
-/
noncomputable section
open PowerSeries H4.LM.Todd H4.Work.T06
namespace H4.Stacks433.A7
variable {R : Type} [Ring R]
set_option maxHeartbeats 900000

private def Agree (a b : PowerSeries R) : Prop := ∀ n, n ≤ 6 → coeff n a = coeff n b

namespace Agree
variable {a b c d : PowerSeries R}

private theorem refl (a : PowerSeries R) : Agree a a := fun _ _ => rfl
private theorem symm (h : Agree a b) : Agree b a := fun i hi => (h i hi).symm
private theorem trans (h : Agree a b) (g : Agree b c) : Agree a c :=
  fun i hi => (h i hi).trans (g i hi)

private theorem mul (h : Agree a b) (g : Agree c d) : Agree (a*c) (b*d) := by
  intro n hn
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hmem => ?_
  have e : i + j = n := by simpa using hmem
  rw [h i (by omega),g j (by omega)]

private theorem sandwich (l r : (PowerSeries R)ˣ) :
    Agree a b ↔ Agree (l.val * a * r.val) (l.val * b * r.val) := by
  refine ⟨fun h => ((refl _).mul h).mul (refl _),fun h => ?_⟩
  have g := ((refl (l⁻¹).val).mul h).mul (refl (r⁻¹).val)
  simpa only [← mul_assoc,Units.inv_mul,one_mul,Units.mul_inv_cancel_right] using g

end Agree

private def series (a : ℕ → R) : (PowerSeries R)ˣ :=
  ⟨totalSix a, (totalSix a).invOfUnit 1, mul_invOfUnit _ _ (total_constant a),
    invOfUnit_mul _ _ (total_constant a)⟩

private theorem coeff_series {a : ℕ → R} (ha : a 0 = 1) (i : ℕ) (hi : i ≤ 6) :
    coeff i (series a).val = a i := by
  change coeff i (totalSix a) = _
  rw [totalSix,coeff_mk,if_pos hi]
  split
  · subst i; exact ha.symm
  · rfl

private theorem product_coeff {a b : ℕ → R} (ha : a 0 = 1) (hb : b 0 = 1)
    {n : ℕ} (hn : n ≤ 6) :
    coeff n (series a * series b).val = whitneySum a b n := by
  rw [Units.val_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,whitneySum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [coeff_series ha i (by omega),coeff_series hb _ (by omega)]

private theorem commute_series {a b : ℕ → R} (h : ∀ i j, Commute (a i) (b j)) :
    Commute (series a) (series b) := by
  apply Units.ext
  ext n
  rw [Units.val_mul,Units.val_mul,coeff_mul,coeff_mul,← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ _ => ?_
  change coeff j (totalSix a) * coeff i (totalSix b) =
    coeff i (totalSix b) * coeff j (totalSix a)
  simp only [totalSix,coeff_mk]
  split_ifs <;> simp [Commute.eq (h j i)]

private theorem inv_series {a b : (PowerSeries R)ˣ} (h : Agree a.val b.val) :
    Agree (a⁻¹).val (b⁻¹).val := by
  have e := ((Agree.refl (b⁻¹).val).mul h).mul (Agree.refl (a⁻¹).val)
  rw [Units.inv_mul,one_mul,mul_assoc,Units.mul_inv,mul_one] at e
  exact e.symm

private theorem virtual_series (a b : ℕ → R) :
    Agree (series (virtual a b)).val (series a * (series b)⁻¹).val := by
  intro i hi
  rw [coeff_series (virtual_zero a b) _ hi]
  rfl

def relativeSeries (a t : ℕ → R) : ℕ → R :=
  virtual (virtual (fun _ => 0) a) (virtual (fun _ => 0) t)

private theorem inverse_series (a : ℕ → R) :
    Agree (series (virtual (fun _ => 0) a)).val ((series a)⁻¹).val := by
  have e : series (fun _ => (0 : R)) = 1 := by
    apply Units.ext
    ext i
    change coeff i (totalSix (fun _ => (0 : R))) = coeff i (1 : PowerSeries R)
    simp only [totalSix,coeff_mk,coeff_one,ite_self]
  simpa only [e,one_mul] using virtual_series (fun _ => 0) a

private theorem relative_series (a t : ℕ → R) :
    Agree (series (relativeSeries a t)).val ((series a)⁻¹ * series t).val := by
  apply (virtual_series _ _).trans
  have et := inv_series (inverse_series t)
  rw [inv_inv] at et
  exact (inverse_series a).mul et

private theorem rearrange (x t u v : (PowerSeries R)ˣ) (comm : Commute u t) :
    Agree (x⁻¹*t).val ((u⁻¹*t)*(v⁻¹*t)).val ↔ Agree (x*t).val (v*u).val := by
  rw [Agree.sandwich x (t⁻¹*v*u)]
  have e : x * (x⁻¹*t) * (t⁻¹*v*u) = v*u := by group
  have f : x * (u⁻¹*t*(v⁻¹*t)) * (t⁻¹*v*u) = x*t := by
    calc
      _ = x * u⁻¹ * (t*u) := by group
      _ = _ := by rw [← comm.eq]; group
  simp only [← Units.val_mul,e,f]
  exact ⟨Agree.symm,Agree.symm⟩

/-- X = S の Segre 作用、T = 底、U, V = 二つの因子から引き戻した作用。 -/
theorem relative_iff (x t u v : ℕ → R) (hx : x 0 = 1) (ht : t 0 = 1)
    (hu : u 0 = 1) (hv : v 0 = 1) (comm : ∀ i j, Commute (u i) (t j)) :
    (∀ n, 1 ≤ n → n ≤ 6 → relativeSeries x t n =
      whitneySum (relativeSeries u t) (relativeSeries v t) n) ↔
    (∀ n, 1 ≤ n → n ≤ 6 → whitneySum x t n = whitneySum v u n) := by
  have lhs : (∀ n, 1 ≤ n → n ≤ 6 → relativeSeries x t n =
      whitneySum (relativeSeries u t) (relativeSeries v t) n) ↔
      Agree (series (relativeSeries x t)).val
        (series (relativeSeries u t) * series (relativeSeries v t)).val := by
    have z (w : ℕ → R) : relativeSeries w t 0 = 1 := virtual_zero _ _
    constructor
    · intro e i hi
      rw [coeff_series (z x) _ hi,product_coeff (z u) (z v) hi]
      cases i with
      | zero => simp [whitneySum,z]
      | succ => exact e _ (by omega) hi
    · intro e i h hi
      simpa only [coeff_series (z x) i hi,product_coeff (z u) (z v) hi] using e i hi
  have rhs : (∀ n, 1 ≤ n → n ≤ 6 → whitneySum x t n = whitneySum v u n) ↔
      Agree (series x * series t).val (series v * series u).val := by
    constructor
    · intro e i hi
      rw [product_coeff hx ht hi,product_coeff hv hu hi]
      cases i with
      | zero => simp [whitneySum,hx,ht,hu,hv]
      | succ => exact e _ (by omega) hi
    · intro e i _ hi
      simpa only [product_coeff hx ht hi,product_coeff hv hu hi] using e i hi
  rw [lhs,rhs,← rearrange _ _ _ _ (commute_series comm)]
  have l := relative_series x t
  have r := (relative_series u t).mul (relative_series v t)
  exact ⟨fun h => l.symm.trans (h.trans r),fun h => l.trans (h.trans r.symm)⟩

#print axioms relative_iff

/-- 相対項 s を Segre 級数に掛けると、仮想接束の左にその逆級数が掛かる。
作用素の交換は必要ない。 -/
theorem relative_shift (a s t : ℕ → R) (ha : a 0 = 1) (hs : s 0 = 1)
    (n : ℕ) (hn : n ≤ 6) :
    relativeSeries (whitneySum a s) t n =
      whitneySum (virtual (fun _ => 0) s) (relativeSeries a t) n := by
  have e : Agree (series (whitneySum a s)).val (series a * series s).val := by
    intro i hi
    have z : whitneySum a s 0 = 1 := by simp [whitneySum,ha,hs]
    rw [coeff_series z i hi,product_coeff ha hs hi]
  have d := (inv_series e).mul (Agree.refl (series t).val)
  rw [mul_inv_rev,Units.val_mul,mul_assoc] at d
  have g := (relative_series (whitneySum a s) t).trans
    (d.trans ((inverse_series s).mul (relative_series a t)).symm)
  have z (x : ℕ → R) : relativeSeries x t 0 = 1 := virtual_zero _ _
  exact (coeff_series (z _) n hn).symm.trans
    ((g n hn).trans (product_coeff (virtual_zero _ _) (z a) hn))

theorem relative_cancel (a s : ℕ → R) (ha : a 0 = 1) (hs : s 0 = 1)
    (n : ℕ) (hn : n ≤ 6) :
    relativeSeries (whitneySum a s) a n = virtual (fun _ => 0) s n := by
  have z (x : ℕ → R) : virtualSeries x x = 1 :=
    mul_invOfUnit _ _ (total_constant x)
  rw [relative_shift a s a ha hs n hn,whitneySum]
  simp only [relativeSeries,virtual,z,coeff_one,mul_ite,mul_zero,mul_one]
  rw [Finset.sum_eq_single_of_mem n (by simp)]
  · simp
  intro i hi ne
  rw [Finset.mem_range] at hi
  simp [show n - i ≠ 0 by omega]

#print axioms relative_shift
#print axioms relative_cancel
end H4.Stacks433.A7
end
