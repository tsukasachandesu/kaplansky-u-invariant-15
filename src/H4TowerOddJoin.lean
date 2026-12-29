import H4TowerOddBlocks

/-! # 差形式 ψ ⊥ (−φ) の十八個の作用

最初の座標を除いた ψ の九本と、φ の全九本を連結する。
-/
noncomputable section
namespace H4.Tower.Compare
open Kap15 Kap15.Index Kap15.Nine Module CliffordAlgebra
open PfTenKNEvenCliffordBaseChange
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {K D : Type} [Field K] [Ring D] [Algebra K D] {m : ℕ}

theorem off_family {a : Fin (m+1) → K} (ha : a 0 ≠ 0) (s : K)
    (h : Frame (A := D) (quotients a)) :
    ∃ u : Fin (m+1) → End K (D × D),
      (∀ i, u i * u i = algebraMap K _ (s * a i)) ∧
      (∀ i j, i ≠ j → u i * u j = -(u j * u i)) ∧
      ∀ x : D, ∀ i, diag K x * u i = -(u i * diag K x) := by
  obtain ⟨g,hs,ht⟩ := h
  let r := s * a 0
  let u : Fin (m+1) → End K (D × D) :=
    Fin.cons (off r 1 1) (fun i => off r (g i) (-(g i)))
  have h0 : u 0 = off r 1 1 := Fin.cons_zero ..
  have hi (i) : u i.succ = off r (g i) (-(g i)) := Fin.cons_succ ..
  have pair (j : Fin m) : u 0 * u j.succ = -(u j.succ * u 0) := by
    rw [h0,hi]
    apply off_anti <;> simp
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [h0, show s * a 0 = r * 1 by rw [mul_one]]
      apply off_sq <;> simp
    | succ i =>
      have eq : s * a i.succ = r * -quotients a i := by
        unfold r quotients
        field_simp
      rw [hi,eq]
      apply off_sq <;> simp [hs]
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (h rfl).elim
    · exact pair _
    · rw [pair,neg_neg]
    · rename_i i j
      have e := ht j i (fun e => h (congrArg Fin.succ e.symm))
      rw [hi,hi]
      apply off_anti <;> simp only [neg_mul, mul_neg, e, neg_neg]
  · intro x i
    cases i using Fin.cases
    · rw [h0]; exact diag_off _ _ _ _
    · rw [hi]; exact diag_off _ _ _ _

def difference (a : Fin 9 → K) (b : Fin 10 → K) : Fin 19 → K := Fin.append b (-a)

theorem difference_ne {a : Fin 9 → K} {b : Fin 10 → K} (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) (i) : difference a b i ≠ 0 := by
  cases i using Fin.addCases (m := 10) (n := 9) with
  | left i => simpa [difference] using hb i
  | right i => simpa [difference] using ha i

theorem join {a : Fin 9 → K} {b : Fin 10 → K} (ha : a 0 ≠ 0)
    (h : Frame (A := D) (quotients a)) (k : Frame (A := D) (quotients b)) :
    Frame (A := End K (D × D)) (quotients (difference a b)) := by
  obtain ⟨g,hs,ht⟩ := k
  obtain ⟨u,us,ut,mix⟩ := off_family ha (b 0)⁻¹ h
  let w : Fin 18 → End K (D × D) := Fin.append (diag K ∘ g) u
  have L (i : Fin 9) : w (i.castAdd 9) = diag K (g i) := Fin.append_left _ _ i
  have R (i : Fin 9) : w (Fin.natAdd 9 i) = u i := Fin.append_right _ _ i
  have z : difference a b 0 = b 0 := Fin.append_left _ _ (0 : Fin 10)
  refine ⟨w,?_,?_⟩
  · intro i
    unfold quotients
    rw [z]
    cases i using Fin.addCases (m := 9) (n := 9) with
    | left i =>
      have e : difference a b (i.castAdd 9).succ = b i.succ := Fin.append_left _ _ i.succ
      rw [L,e]
      exact diag_sq (hs i)
    | right i =>
      have e : difference a b (Fin.natAdd 9 i).succ = -a i := by
        rw [show (Fin.natAdd 9 i).succ = Fin.natAdd 10 i by ext; simp; omega]
        exact Fin.append_right b (-a) i
      rw [R,e,neg_mul_neg]
      exact us i
  · intro i j ne
    cases i using Fin.addCases (m:=9) (n:=9) <;>
      cases j using Fin.addCases (m:=9) (n:=9)
    · rw [L,L]
      exact diag_anti (ht _ _ (fun e => ne (congrArg (Fin.castAdd 9) e)))
    · rw [L,R]
      exact mix _ _
    · rw [R,L,mix,neg_neg]
    · rw [R,R]
      exact ut _ _ (fun e => ne (congrArg (Fin.natAdd 9) e))

#print axioms off_family
#print axioms join
end H4.Tower.Compare
end
