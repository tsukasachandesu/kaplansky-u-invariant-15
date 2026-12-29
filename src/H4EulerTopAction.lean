import H4EulerTopPolynomial

/-!
# 可換な商束作用が生成する部分環

自己準同型環全体の可換性を仮定せず、同じ九つの関係を積分に移す。
-/
noncomputable section
namespace H4.Stacks433.Two.Ground.TopNumbers
set_option maxHeartbeats 600000
open H4.Stacks433.EulerGeometry

variable {R : Type} [Ring R] (q : ℕ → R)

abbrev generated := Subring.closure (Set.range q)

def lift (j : ℕ) : generated q := ⟨q j,Subring.subset_closure (Set.mem_range_self _)⟩

abbrev commRing (comm : ∀ i j, Commute (q i) (q j)) : CommRing (generated q) :=
  letI : IsMulCommutative (generated q) :=
    Subring.isMulCommutative_closure (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact (comm i j).eq)
  { (inferInstance : Ring (generated q)) with mul_comm := IsMulCommutative.is_comm.comm }

theorem map_monomial (m : Expo) :
    (generated q).subtype (monomial (lift q) m) = monomial q m := by
  simp only [monomial,map_mul,map_pow]
  rfl

theorem product (comm : ∀ i j, Commute (q i) (q j)) (v w : Expo) :
    monomial q (v+w) = monomial q v * monomial q w := by
  let _ := commRing q comm
  rw [← map_monomial,monomial_add (lift q),map_mul,map_monomial,map_monomial]

theorem action_laws (comm : ∀ i j, Commute (q i) (q j)) (u : q 0 = 1)
    (stop : ∀ i, 9 ≤ i → q i = 0)
    (orth : ∀ i, 4 ≤ i → Polar.alternating q i = 0)
    (chern : ∀ j, 6 < j → Projective.chern q j = 0)
    (L : R →+ ℤ) (base : L (monomial q point) = 64) :
    Laws (fun m => L (monomial q m)) := by
  let _ := commRing q comm
  have a : lift q 0 = 1 := Subtype.ext u
  have b : ∀ i, 9 ≤ i → lift q i = 0 := fun i h => Subtype.ext (stop i h)
  have c : ∀ i, 4 ≤ i → Polar.alternating (lift q) i = 0 := by
    intro i hi
    apply (generated q).subtype_injective
    simp only [Polar.alternating,map_sum,map_mul,map_zero]
    exact orth i hi
  have h := Polar.rank_relations q u (comm 1 2) orth (chern 7 (by decide)) (chern 8 (by decide))
  have d : let x := Polar.delta (lift q)
           x ^ 3 * lift q 1 + x ^ 2 * lift q 3 + x * lift q 5 + lift q 7 = 0 ∧
           x ^ 4 + x ^ 3 * lift q 2 + x ^ 2 * lift q 4 + x * lift q 6 + lift q 8 = 0 := by
    constructor <;> apply (generated q).subtype_injective <;>
      simp only [Polar.delta,map_zero]
    · exact h.1
    · exact h.2
  refine ⟨base,fun r w => ?_⟩
  have z := evaluate (lift q) (L.comp (generated q).subtype.toAddMonoidHom) w (terms r)
  rw [polynomial_zero _ a b c d,mul_zero,map_zero] at z
  exact z

#print axioms action_laws

end H4.Stacks433.Two.Ground.TopNumbers
end
