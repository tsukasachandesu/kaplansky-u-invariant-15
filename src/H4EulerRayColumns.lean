import H4EulerRayProduct
import H4EulerLocalWord

/-!
# 切断順とモーメントの積

局所重複度に適した順序で切り、各直線ごとの切断数でまとめ直す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Rays
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
variable {M : Type} [Monoid M] {n : ℕ} (f : Fin n → M) (comm : ∀ i j, Commute (f i) (f j))

include comm in
private theorem bump (t : Fin n → ℕ) (j : Fin n) :
    f j * (List.ofFn fun i => f i ^ t i).prod =
      (List.ofFn fun i => f i ^ (t i + if j = i then 1 else 0)).prod := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have ht : ∀ i : Fin n, (0 : Fin (n+1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
      simp only [List.ofFn_succ,List.prod_cons,↓reduceIte,ht,add_zero,
        pow_succ',mul_assoc]
    | succ j =>
      rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,
        ← mul_assoc,((comm j.succ 0).pow_right _).eq,mul_assoc]
      simpa only [Fin.succ_ne_zero,↓reduceIte,add_zero,Fin.succ_inj] using
        congrArg (f 0 ^ t 0 * ·) (ih (fun i => f i.succ) (fun i j => comm _ _)
          (fun i => t i.succ) j)

include comm in
theorem by_count (l : List (Fin n)) :
    (l.map f).prod = (List.ofFn fun i => f i ^ l.count i).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.count_nil,pow_zero]
    simp [List.ofFn_const]
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons,ih,bump f comm]
    simp [List.count_cons]
end

variable {k : Type} [Field k] [Infinite k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType p] (B : Source p) {n : ℕ} (D : Source p)
    (r : Fin n → (D.Y ⟶ B.Y)) (m : ℤ) (H : Line B.Y)

theorem by_columns {ι : Type} (j : ι → Fin n) (l : List ι) {d : Fin n → ℕ}
    (counts : ∀ i, (l.map j).count i = d i) :
    letI := source_noetherian p D
    Euler.word D.qp (fun i => H.pull (r (j i))) m l = powers B D r m H d := by
  have := source_noetherian p D
  let F := fun i => c₁ D m (H.pull (r i))
  have h := by_count F (fun i j => first_commute D.qp m _ _) (l.map j)
  rw [List.map_map] at h
  simp only [counts] at h
  exact h

#print axioms by_columns

end H4.Stacks433.EulerGeometry.Rays
end
