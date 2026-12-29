import H4Todd

/-!
# 相対接束の完全列に対する補正項の積公式

Whitney 和を六次まで展開する。対の三乗和を用いて 2 で割らずに比較する。
-/
noncomputable section
namespace H4.Work.T06
open H4.LM
open scoped IsMulCommutative
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def whitneySum {R : Type*} [Ring R] (a b : ℕ → R) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), a i * b (n-i)

private theorem expansion {R : Type*} [CommRing R] (a b : ℕ → R)
    (ha : a 0 = 1) (hb : b 0 = 1) :
    Todd.t (whitneySum a b) = Todd.t a + Todd.t b ∧
    Todd.t2 (whitneySum a b) = Todd.t2 a + Todd.t a * Todd.t b + Todd.t2 b := by
  have s : Todd.s3 (whitneySum a b) = Todd.s3 a + Todd.s3 b := by
    simp only [Todd.s3,whitneySum,Finset.sum_range_succ,Finset.sum_range_zero,
      Nat.reduceSub,ha,hb]
    ring
  have e : Todd.pairCubes (whitneySum a b) =
      Todd.pairCubes a + Todd.s3 a * Todd.s3 b + Todd.pairCubes b := by
    simp only [Todd.pairCubes,Todd.s3,whitneySum,Finset.sum_range_succ,
      Finset.sum_range_zero,Nat.reduceSub,ha,hb]
    ring
  unfold Todd.t Todd.t2
  rw [s,e]
  constructor <;> ring

theorem multiplicative {R : Type*} [Ring R] (a b : ℕ → R)
    (ha : a 0 = 1) (hb : b 0 = 1)
    (aa : ∀ i j, Commute (a i) (a j)) (ab : ∀ i j, Commute (a i) (b j))
    (bb : ∀ i j, Commute (b i) (b j)) :
    Todd.t (whitneySum a b) = Todd.t a + Todd.t b ∧
    Todd.t2 (whitneySum a b) = Todd.t2 a + Todd.t a * Todd.t b + Todd.t2 b := by
  let B := Subring.closure (Set.range a ∪ Set.range b)
  have : IsMulCommutative B := by
    apply Subring.isMulCommutative_closure
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩) _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact aa _ _
    · exact ab _ _
    · exact (ab _ _).symm
    · exact bb _ _
  let f : ℕ → B := fun n => ⟨a n,Subring.subset_closure (Or.inl ⟨n,rfl⟩)⟩
  let g : ℕ → B := fun n => ⟨b n,Subring.subset_closure (Or.inr ⟨n,rfl⟩)⟩
  have e : (fun n => B.subtype (whitneySum f g n)) = whitneySum a b := by
    funext i
    simp only [whitneySum,map_sum,map_mul]
    rfl
  obtain ⟨s,t⟩ := expansion f g (Subtype.ext ha) (Subtype.ext hb)
  have s' := congrArg B.subtype s
  have t' := congrArg B.subtype t
  simp only [map_add,map_mul,Todd.map_t,Todd.map_t2,e] at s' t'
  exact ⟨s',t'⟩

#print axioms multiplicative
end H4.Work.T06
end
