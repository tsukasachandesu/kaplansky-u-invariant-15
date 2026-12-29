import H4TowerOddAction
import WeakStep

/-! # 差形式の二次曲面で斜体を保つ

差の次元が 2n+1 で、その偶 Clifford 代数が次元 2^n に作用すれば、
指数低下から得る反交換系が division_of_frame に矛盾する。
-/
noncomputable section
namespace H4.Tower.Compare
open Kap15 Kap15.Index Kap15.Nine Module CliffordAlgebra
open PfTenKNEvenCliffordBaseChange
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [NeZero (2 : K)] {n : ℕ}

abbrev Small {K : Type} [Field K] {n : ℕ} (q : Fin (2*n+1) → K) :=
  Acts K (OddEven (n := n) q) (2^n)

theorem Small.keeps {q : Fin (2*n+3) → K} (hq : ∀ i, q i ≠ 0)
    (h : Small (n := n+1) q)
    [Fact (∀ t : ChartFrac K (2*n), t^2 ≠ radicand (m := 2*n) q + 0*t)]
    {D : Type} [Ring D] [Algebra K D] [Nontrivial D] [Module.Finite K D]
    [NoZeroDivisors D] : H4Index.StaysDivision K (Chart (m := 2*n) q) D := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  by_contra bad
  have fr := H4Index.frame (A := D) (m := 2*n) q bad
  let c := q ∘ H4Index.order (2*n)
  have dom := division_of_frame (n := n+1) (A := D) (a := c) (fun i => hq _) fr
  let e : (Diag q).IsometryEquiv (Diag c) :=
    ⟨LinearEquiv.funCongrLeft K K (H4Index.order (2*n)), fun x => by
      simp only [Diag, QuadraticMap.weightedSumSquares_apply]
      exact (H4Index.order (2*n)).sum_comp (fun j => q j • (x j * x j))⟩
  let u := evenEquivOfIsometry e
  obtain ⟨hf, hr, _⟩ := cliffordEven_finrank_and_center (n := n+1) q hq
  exact Acts.not_domain (n := n) h hr
    (Function.Injective.noZeroDivisors u u.injective (map_zero _) (map_mul _))

theorem Small.residual {L : Type} [Field L] [Algebra K L] [NeZero (2 : L)]
    {q : Fin (2*n+3) → K} (h : Small (n := n+1) q)
    {c : Fin (2*n+1) → L} (hc : ∀ i, c i ≠ 0)
    (s : SplitsOne (n := 2*n) (fun i => algebraMap K L (q i)) c) :
    Small (n := n) c := by
  let : Invertible (2 : L) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨e⟩ := s
  let u := (evenEquivOfIsometry e).trans (diagonalPlane c (hc 0))
  have a := (Acts.base L h).comp (cliffordEvenBaseChange (E := L) q).toAlgHom
  have b := a.comp u.symm.toAlgHom
  rw [pow_succ'] at b
  exact Acts.half b

theorem Small.keeps_nine {q : Fin (2*n+3) → K} (hq : ∀ i, q i ≠ 0)
    (h : Small (n := n+1) q)
    [Fact (∀ t : ChartFrac K (2*n), t^2 ≠ radicand (m := 2*n) q + 0*t)]
    {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (NineAlg a)) :
    KeepsDivision a (algebraMap K (Chart (m := 2*n) q)) := by
  obtain ⟨hf,hr,_⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  have : Nontrivial (NineAlg a) := Module.nontrivial_of_finrank_pos (R := K) (by rw [hr]; decide)
  have : NoZeroDivisors (Chart (m := 2*n) q ⊗[K] NineAlg a) :=
    Small.keeps (D := NineAlg a) (n := n) hq h
  let u := cliffordEvenBaseChange (E := Chart (m := 2*n) q) a
  exact Function.Injective.noZeroDivisors u u.injective (map_zero _) (map_mul _)

#print axioms Small.keeps
#print axioms Small.residual
#print axioms Small.keeps_nine
end H4.Tower.Compare
end
