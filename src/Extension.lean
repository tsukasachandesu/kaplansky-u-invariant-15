import QuadIndex
import IndexTower

/-!
# Index reduction bounds for both orders of the flag construction
-/

namespace Kap15
open scoped TensorProduct
open Index

variable {K : Type} [Field K] [NeZero (2 : K)] {m g h r : ℕ}
  {A : Type} [Ring A] [Algebra K A]

abbrev TensorBound (K E : Type) [Field K] [Field E] [Algebra K E] (g : ℕ)
    (D : Type) [Ring D] [Algebra K D] := IndexBound E g (E ⊗[K] D)

set_option maxHeartbeats 900000 in
theorem division_chart_bound [Nontrivial A] [Module.Finite K A] [NoZeroDivisors A]
    (b : Fin (m+3) → K) (hb : ∀ i, b i ≠ 0)
    [hs : Fact (∀ t : ChartFrac K m, t ^ 2 ≠ radicand b + 0*t)]
    (hc : ScalarCenter (ChartFrac K m) (ChartFrac K m ⊗[K] A))
    (hr : Module.finrank K A = 4 ^ r) (hg : g ≤ r) (hl : g < r ∨ 2*g ≤ m) :
    TensorBound K (Chart b) g A := by
  let L := ChartFrac K m
  let Q := Chart b
  let B := L ⊗[K] A
  have hrQ : Module.finrank Q (Q ⊗[K] A) = 4 ^ r := by
    rw [Module.finrank_baseChange, hr]
  haveI : Nontrivial (Q ⊗[K] A) := Module.nontrivial_of_finrank_pos (R := Q)
    (by rw [hrQ]; positivity)
  by_cases hm : 2*r ≤ m
  · have := large_chart_domain hr b hb hm
    exact .division hg hrQ
  have hsmall : g < r := by omega
  have hdim : Module.finrank L B = 4 ^ r := by
    rw [Module.finrank_baseChange, hr]
  haveI : Nontrivial B := Module.nontrivial_of_finrank_pos (R := L) (by rw [hdim]; positivity)
  haveI : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) (algebraMap K L).injective
  haveI : NoZeroDivisors B := mvPoly_noZeroDivisors (m+1) K A
  apply IndexBound.equiv (reassociate K L Q A)
  rcases quad_tensor_div_or_m2 (L := L) (B := B) (by omega : 1 ≤ r) hdim hc
      (radicand b) hs.out with hd | ⟨D, _, _, _, _, _, hrD, ⟨e⟩⟩
  · have hrB : Module.finrank Q (Q ⊗[L] B) = 4 ^ r := by
      rw [Module.finrank_baseChange, hdim]
    haveI : Nontrivial (Q ⊗[L] B) :=
      Module.nontrivial_of_finrank_pos (R := Q) (by rw [hrB]; positivity)
    exact .division hg hrB
  · exact .equiv e (.matrix (.division (by omega : g ≤ r-1) hrD))

theorem IndexBound.extend (hi : IndexBound K h A)
    (b : Fin (m+3) → K) (hb : ∀ i, b i ≠ 0)
    [Fact (∀ t : ChartFrac K m, t ^ 2 ≠ radicand b + 0*t)]
    (hc : ScalarCenter (ChartFrac K m) (ChartFrac K m ⊗[K] A))
    (hg : g ≤ h) (hl : g < h ∨ 2*g ≤ m) :
    TensorBound K (Chart b) g A := by
  induction hi with
  | division hr hd =>
    exact division_chart_bound b hb hc hd (hg.trans hr) (by omega)
  | @matrix D _ _ _ ih =>
    exact .equiv (matrixTensorEquiv K (Chart b) D)
      (.matrix (ih (hc.transfer (matrixTensorEquiv K (ChartFrac K m) D)).of_matrix))
  | equiv e _ ih =>
    exact .equiv (extendEquiv (Chart b) e) (ih (hc.transfer (extendEquiv (ChartFrac K m) e)))

abbrev OddEven {n : ℕ} {F : Type} [CommRing F] (a : Fin (2*n+1) → F) :=
  CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a)

theorem odd_center {n : ℕ} (a : Fin (2*n+1) → K) (ha : ∀ i, a i ≠ 0)
    (L : Type) [Field L] [Algebra K L] : ScalarCenter L (L ⊗[K] OddEven a) := by
  haveI : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) (algebraMap K L).injective
  have h := (cliffordEven_finrank_and_center (n := n)
    (fun i => algebraMap K L (a i)) (fun i => (map_ne_zero _).mpr (ha i))).2.2
  exact ScalarCenter.transfer h (cliffordEvenBaseChange a)

theorem odd_bound_step {n : ℕ}
    (a : Fin (2*n+1) → K) (ha : ∀ i, a i ≠ 0) (hi : IndexBound K h (OddEven a))
    (b : Fin (m+3) → K) (hb : ∀ i, b i ≠ 0)
    [Fact (∀ t : ChartFrac K m, t ^ 2 ≠ radicand b + 0*t)]
    (hg : g ≤ h) (hl : g < h ∨ 2*g ≤ m) :
    IndexBound (Chart b) g (OddEven (fun i => algebraMap K (Chart b) (a i))) :=
  .equiv (cliffordEvenBaseChange a) (hi.extend b hb (odd_center a ha _) hg hl)

theorem LargeIndex.bound {a : Fin 15 → K} (hi : LargeIndex a) (ha : ∀ i, a i ≠ 0) :
    IndexBound K 6 (EvenAlg a) := by
  rcases hi with hd | ⟨D, _, _, _, _, _, hrD, ⟨e⟩⟩
  · obtain ⟨hf, hr, _⟩ := cliffordEven_finrank_and_center (n := 7) a ha
    haveI : Nontrivial (EvenAlg a) :=
      Module.nontrivial_of_finrank_pos (R := K) (by rw [hr]; positivity)
    exact .division (by decide : 6 ≤ 7) hr
  · exact .equiv e (.matrix (.division (le_refl 6) hrD))

end Kap15
