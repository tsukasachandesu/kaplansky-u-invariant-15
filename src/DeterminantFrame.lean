import Ramified

/-!
# The determinant when only one parameter remains

If all fifteen orthogonal columns have a common multiplier l, fourteen
other factors are constants, and the last factor is p(T), the determinant
exhibits an explicit rescaling of l to p(T) times a ground-field constant.
-/

namespace Kap15.Subform

theorem multiplier_square {K : Type} [Field K] {a : Fin 15 → K} {b : Fin 14 → K}
    {l p : K} {t : Fin 15 → K} {w : Fin 14 → Fin 15 → K}
    (ha : ∀ i, a i ≠ 0) (hl : l ≠ 0)
    (ht : Q a t = l*p) (hw : Gram a w (fun i => l*b i)) (ho : ∀ i, B a t (w i) = 0) :
    ∃ s : K, s^2*l = p*((∏ i, b i)/(∏ i, a i)) := by
  have he := (hw.cons t ht ho).determinant
  rw [Fin.prod_univ_succ (Fin.cons (l*p) (fun i => l*b i) : Fin 15 → K)] at he
  simp only [Fin.cons_zero,Fin.cons_succ,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] at he
  let M := Matrix.of (Fin.cons t w)
  have ha' : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  refine ⟨M.det / l^8,?_⟩
  rw [div_pow,div_mul_eq_mul_div,← mul_div_assoc,
    div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 8 hl)) ha']
  change M.det^2 * _ = _ at he
  linear_combination l*he

open Polynomial
variable {K : Type} [Field K]

theorem no_full_frame [Infinite K] [NeZero (2 : K)] {a : Fin 15 → K}
    (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    {b : Fin 14 → K} (hb : ∀ i, b i ≠ 0)
    {p : K[X]} (hp : Irreducible p) (hd : p.natDegree = 2)
    {l : RatFunc K} (hl : l ≠ 0)
    {t : Fin 15 → RatFunc K} {w : Fin 14 → Fin 15 → RatFunc K}
    (ht : Q (fun i => algebraMap K (RatFunc K) (a i)) t =
      l * algebraMap K[X] (RatFunc K) p)
    (hw : Gram (fun i => algebraMap K (RatFunc K) (a i)) w
      (fun i => l * algebraMap K (RatFunc K) (b i)))
    (ho : ∀ i, B (fun j => algebraMap K (RatFunc K) (a j)) t (w i) = 0) :
    False := by
  let j := algebraMap K (RatFunc K)
  have ha' (i) : j (a i) ≠ 0 := (map_ne_zero_iff _ j.injective).mpr (ha i)
  obtain ⟨s,hs⟩ := multiplier_square (b := fun i => j (b i)) ha' hl ht hw ho
  let k := (∏ i, b i) / (∏ i, a i)
  have hk : k ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hb i))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i))
  apply no_quadratic_scale ha hi hp hd (b := fun i => k * b i) (by decide)
    (fun i => mul_ne_zero hk (hb i)) (W := fun i u => s*w i u)
  have he : (fun i => s^2*(l*j (b i))) =
      fun i => algebraMap K[X] (RatFunc K) p * j (k*b i) := by
    funext i
    rw [← mul_assoc,hs,map_mul,mul_assoc]
    simp only [k,j,map_div₀,map_prod]
  rw [← he]
  exact hw.scale s

end Kap15.Subform
