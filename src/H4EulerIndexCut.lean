import H4EulerIndexPairs

/-! # 残余の対角座標を切ってから双曲対を用いる -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
namespace H4.Stacks433.Two.Ground.Rational
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
attribute [local instance] noethStage stageIntegral rootsChar
variable {F K : Type} [Field F] [Field K]

open H4.Generic.Cycles.Low
variable {W : Scheme.{0}} [AlgebraicGeometry.IsNoetherian W] {L : Cycles.Frames W}
    [CharZero K] {p : W ⟶ Spec (.of K)} [LocallyOfFiniteType p] (qp : QuasiProjective p)

/-- 指定した閉集合の上で消える冪を、残余の座標の本数だけ延長する。 -/
theorem through (m : ℤ) (r : ℕ) {ι : Type} (w : ι → L.Section) (l : List ι) (x : W)
    (h : ∀ y ≤ x, (∀ i ∈ l, val (w i) y = 0) → (Work.T04.first L m qp ^ r) (prime m y) = 0) :
    (Work.T04.first L m qp ^ (r + l.length)) (prime m x) = 0 := by
  induction l generalizing x with
  | nil => exact h x le_rfl (by simp)
  | cons i l ih =>
    let a := Work.T04.first L m qp
    let b := a ^ (r+l.length)
    have step (y : W) (hy : y ≤ x) (e : val (w i) y = 0) : b (prime m y) = 0 := by
      apply ih y
      intro t ht v
      apply h t (ht.trans hy)
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact zero_of_le _ ht e
      exact v j hj
    rw [List.length_cons,← Nat.add_assoc]
    by_cases hx : val (w i) x = 0
    · rw [pow_succ']
      change a (b (prime m x)) = 0
      rw [step _ le_rfl hx,map_zero]
    have u := (nz (w i) x).mp hx
    rw [pow_succ]
    change b (Work.T04.first L m qp (prime m x)) = 0
    rw [first_prime,← L.firstPrime_eq m (w i) u]
    apply of_primes b.ker
    intro y hy
    obtain ⟨t,g⟩ := support_cut _ u hy
    exact step y t.1.le g

theorem after_residual {m n : ℕ} (w : Fin m → L.Section)
    (u v : Fin (n+1) → L.Section) (z : L.Section)
    (eq : ∀ y, AllZero w y → dot u v y + val z y ^ 2 = 0)
    (gen : ∀ y, AllZero w y → AllZero u y → AllZero v y → val z y ≠ 0) :
    Work.T04.first L 2 qp ^ (n+1+m) = 0 := by
  apply ext_prime
  intro x
  rw [← show (List.finRange m).length = m from List.length_finRange]
  refine through qp 2 (n+1) w (List.finRange m) x ?_
  intro y _ hy
  have t (a : W) (ha : a ≤ y) : AllZero w a :=
    fun i => zero_of_le _ ha (hy i (List.mem_finRange _))
  exact quadric_power qp u v z y (fun a ha => eq a (t a ha))
    (fun a ha l r e => (gen a (t a ha) l r e).elim)

#print axioms through
#print axioms after_residual

end H4.Stacks433.Two.Ground.Rational
end
