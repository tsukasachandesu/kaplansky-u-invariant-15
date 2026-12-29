import H4Eq10Todd

/-! # 可換な作用素の基本類での等式から補正作用の等式を導く -/
noncomputable section
open H4.LM H4.LM.Todd H4.Work.T06 H4.Stacks433.EulerGeometry
open scoped IsMulCommutative
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private theorem map_first {R T : Type} [Ring R] [Ring T] (f : R →+* T) (a b : ℕ → R) :
    f (t (A7.relativeSeries a b)) = t (A7.relativeSeries (f ∘ a) (f ∘ b)) := by
  rw [← A7.map_relative]
  exact map_t f _

private theorem map_second {R T : Type} [Ring R] [Ring T] (f : R →+* T) (a b : ℕ → R) :
    f (t2 (A7.relativeSeries a b)) = t2 (A7.relativeSeries (f ∘ a) (f ∘ b)) := by
  rw [← A7.map_relative]
  exact map_t2 f _

variable {G : Type} [AddCommGroup G]

/-- 基本類を殺す作用のイデアル。Chow 群自体の乗法は使わない。 -/
private def annihilate (S : Subring (AddMonoid.End G)) (e : G) : Ideal S where
  carrier := {x | S.subtype x e = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    exact (congrArg₂ (· + ·) hx hy).trans (zero_add _)
  smul_mem' := by
    intro x y hy
    exact (congrArg (S.subtype x) hy).trans (map_zero _)

theorem on_fundamental (D B Q : ℕ → AddMonoid.End G) (h : AddMonoid.End G) (e : G)
    (d : D 0 = 1) (q : Q 0 = 1) (nil : (h^4) e = 0)
    (eq : ∀ i, B i e = whitneySum D (normal h) i e)
    (comm : ∀ a ∈ Set.range D ∪ Set.range B ∪ Set.range Q ∪ {h},
       ∀ b ∈ Set.range D ∪ Set.range B ∪ Set.range Q ∪ {h}, Commute a b) :
    t (A7.relativeSeries B Q) e = t (A7.relativeSeries D Q) e + 4 • (h^3) e ∧
    t2 (A7.relativeSeries B Q) e =
      t2 (A7.relativeSeries D Q) e + 4 • t (A7.relativeSeries D Q) ((h^3) e) := by
  let S := Subring.closure (Set.range D ∪ Set.range B ∪ Set.range Q ∪ {h})
  have : IsMulCommutative S := Subring.isMulCommutative_closure comm
  let i := S.subtype
  let a : ℕ → S := fun j ↦
    ⟨D j,Subring.subset_closure (.inl (.inl (.inl ⟨j,rfl⟩)))⟩
  let b : ℕ → S := fun j ↦
    ⟨B j,Subring.subset_closure (.inl (.inl (.inr ⟨j,rfl⟩)))⟩
  let c : ℕ → S := fun j ↦ ⟨Q j,Subring.subset_closure (.inl (.inr ⟨j,rfl⟩))⟩
  let l : S := ⟨h,Subring.subset_closure (.inr rfl)⟩
  let φ := Ideal.Quotient.mk (annihilate S e)
  have same (x y : S) : φ x = φ y ↔ i x e = i y e := by
    rw [Ideal.Quotient.eq]
    exact sub_eq_zero
  have z : φ l ^ 4 = 0 := by
    rw [← map_pow,← map_zero φ,same,map_pow,map_zero]
    exact nil
  have E : φ ∘ b = whitneySum (φ ∘ a) (normal (φ l)) := by
    rw [← map_normal,← A7.map_sum_terms]
    funext j
    rw [Function.comp_apply,Function.comp_apply,same]
    have w := congrFun (A7.map_sum_terms i a (normal l)) j
    rw [map_normal] at w
    exact (eq j).trans (congrArg (fun r : AddMonoid.End G ↦ r e) w.symm)
  have H := relative_terms _ _ _ _ z
    (show (φ ∘ a) 0 = 1 from (congrArg φ (show a 0 = 1 from Subtype.ext d)).trans (map_one _))
    (show (φ ∘ c) 0 = 1 from (congrArg φ (show c 0 = 1 from Subtype.ext q)).trans (map_one _)) E
  have p : φ (t (A7.relativeSeries b c)) =
      φ (t (A7.relativeSeries a c) + 4 • l^3) ∧
      φ (t2 (A7.relativeSeries b c)) =
      φ (t2 (A7.relativeSeries a c) + 4 • (t (A7.relativeSeries a c) * l^3)) := by
    simp only [map_first,map_second,map_add,map_nsmul,map_pow,map_mul]
    have four (x : S ⧸ annihilate S e) : 4 • x = 4*x := by
      rw [nsmul_eq_mul,Nat.cast_ofNat]
    rw [four,four,H.1,H.2,mul_assoc (4 : S ⧸ annihilate S e),mul_comm (φ l ^ 3)]
    exact ⟨rfl,rfl⟩
  rw [same,same] at p
  simp only [map_first,map_second,map_add,map_nsmul,map_pow,map_mul] at p
  exact p

#print axioms on_fundamental
end H4.Stacks433.Eq10
end
