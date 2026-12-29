import H4LinesProduct
import H4EulerRecoverGroup
import H4FlagTestChow

/-! # 射影空間の積で通常の単項式を取り出す写像 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.Work.T06
open H4.Work.T09.GrNumbers.Ordered
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Lines
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000
open H4.FlagTests
open scoped Classical
variable {n : ℕ} (A : Tuple n)

abbrev hyper := Work.T04.asLine (Work.T04.Hyperplane.bundle (head A))

theorem atlas : Fiber.Charts A.p (ambient A).f (frames (hyper A)) 14 :=
  Polar.ambient_charts (IsPullback.of_hasPullback (projectiveMap ℚ 14) A.p)

instance ambient_sm : Smooth (ambient A).f := (atlas A).smooth
instance ambient_geom : GeometricallyIntegral (ambient A).f := (atlas A).integral

abbrev hOp (m : ℤ) := c₁ (ambient A) m (hyper A)

theorem vanish_fifteen (m : ℤ) : hOp A m ^ 15 = 0 := by
  have := source_noetherian A.p (ambient A)
  let l := fun _ : Fin 15 => hyper A
  have h := Euler.no_common_zero (ambient A).qp l (Homogeneous.std (head A))
    (Homogeneous.std_regular (head A)) m Finset.univ.toList (by
      intro x
      obtain ⟨i,hi⟩ := Homogeneous.std_spans (head A) x
      exact ⟨i,by simp,hi⟩)
  have e (a : List (Fin 15)) : Euler.word (ambient A).qp l m a = hOp A m ^ a.length := by
    induction a with
    | nil => rw [List.length_nil,pow_zero]; rfl
    | cons i a ih => rw [Euler.word_cons,ih,List.length_cons,pow_succ']; rfl
  rw [e,Finset.length_toList,Finset.card_univ,Fintype.card_fin] at h
  exact h

def pick (m : ℤ) (i : ℕ) : CH (ambient A).Y m →+ CH A.Y m :=
  (sendAt m (ambient A)).comp (hOp A m ^ (14-i))

theorem pick_power (m : ℤ) {i : ℕ} (hi : i ≤ 14) (j : ℕ) (x : CH A.Y m) :
    pick A m i ((hOp A m ^ j) (pullB (ambient A) m x)) = if i = j then x else 0 := by
  have := source_noetherian A.p (ambient A)
  change sendAt m (ambient A) (((hOp A m ^ (14-i)) * (hOp A m ^ j))
    (pullB (ambient A) m x)) = _
  rw [← pow_add]
  by_cases h : 14-i+j ≤ 14
  · refine ((atlas A).projection (ambient A).qp m _ h x).trans ?_
    exact if_congr (by omega) rfl rfl
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 15 ≤ 14-i+j by omega)
    rw [if_neg (by omega : i ≠ j),hb,pow_add,vanish_fifteen]
    exact map_zero _

#print axioms pick_power

def coordinates (m : ℤ) : (d : ℕ) → List ℕ → (CH (spaces d).Y m →+ CH pt m)
  | 0, _ => AddMonoidHom.id _
  | d+1, a => (coordinates m d a.tail).comp (pick (spaces d) m (a.headD 0))

def coeff (d : ℕ) (a : List ℕ) : CH (spaces d).Y 8 →+ ZMod 8 :=
  (modEight (genericCoeff pt)).comp (coordinates 8 d a)

theorem coeff_power (a : List ℕ) (ha : a.headD 0 ≤ 14) (j : ℕ)
    (x : CH (spaces n).Y 8) :
    coeff (n+1) a ((hOp (spaces n) 8 ^ j) (pullB (ambient (spaces n)) 8 x)) =
      if a.headD 0 = j then coeff n a.tail x else 0 := by
  change coeff n a.tail (pick (spaces n) 8 (a.headD 0)
    ((hOp (spaces n) 8 ^ j) (pullB (ambient (spaces n)) 8 x))) = _
  rw [pick_power _ 8 ha,apply_ite (coeff n a.tail),map_zero]

theorem constant_coeff :
    coeff 0 [] (prime 8 (genericPoint pt)) = 1 := by
  change modEight (genericCoeff pt) (reduce 8 (prime 0 (genericPoint pt))) = 1
  rw [modEight_reduce,genericCoeff_prime,Int.cast_one]

#print axioms coeff_power
#print axioms constant_coeff

end H4.Stacks433.EulerGeometry.Lines
end
