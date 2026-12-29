import H4TowerTenSpinor

/-! # Annihilators for five hyperbolic pairs

Proof by @xdaybreakerx (OpenMathAgents). Extracted from the supplied Q9class.lean,
retaining the original namespaces, for H4 on Lean 4.33.1.
https://github.com/lefttosolve2/open-math-agents/blob/04d677676a74a0d74fabcbf0aeafd8382e3a85bf/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

namespace PfTenKNFivePairs

open PfTenKNSplitSpinor
open scoped Matrix

variable {F : Type*} [Field F]

/-- Label the exterior basis by the five binary digits of an index. -/
def bitLabel (m : Fin 32) (i : Fin 5) : Bool := m.val.testBit i.val

private theorem bitLabel_surjective : Function.Surjective bitLabel := by
  decide

private def flippedLabel (i : Fin 5) (m : Fin 32) : Fin 32 :=
  ⟨m.val ^^^ (2 ^ i.val), Nat.xor_lt_two_pow (show m.val < 2 ^ 5 from m.isLt)
    (Nat.pow_lt_pow_right (by decide) i.isLt)⟩

private theorem flipBit_label (i : Fin 5) (m : Fin 32) :
    flipBit 5 i (bitLabel m) = bitLabel (flippedLabel i m) := by
  decide +revert

private def bivector (s : Spinors F 5) : Matrix (Fin 5) (Fin 5) F :=
  !![0, s (bitLabel 3), s (bitLabel 5), s (bitLabel 9), s (bitLabel 17);
    -s (bitLabel 3), 0, s (bitLabel 6), s (bitLabel 10), s (bitLabel 18);
    -s (bitLabel 5), -s (bitLabel 6), 0, s (bitLabel 12), s (bitLabel 20);
    -s (bitLabel 9), -s (bitLabel 10), -s (bitLabel 12), 0, s (bitLabel 24);
    -s (bitLabel 17), -s (bitLabel 18), -s (bitLabel 20), -s (bitLabel 24), 0]

private def pfaffian4 (w : Matrix (Fin 5) (Fin 5) F) (i j k l : Fin 5) : F :=
  w i j * w k l - w i k * w j l + w i l * w j k

private def complement (i : Fin 5) : Fin 32 := flippedLabel i 31

/-- The signed coordinates of the four-form obtained by subtracting the
Pfaffian of the degree-two part from the scaled degree-four part. -/
private def dualFour (s : Spinors F 5) : Fin 5 → F :=
  let a := s (bitLabel 0)
  let w := bivector s
  ![a * s (bitLabel (complement 0)) - pfaffian4 w 1 2 3 4,
    -(a * s (bitLabel (complement 1)) - pfaffian4 w 0 2 3 4),
    a * s (bitLabel (complement 2)) - pfaffian4 w 0 1 3 4,
    -(a * s (bitLabel (complement 3)) - pfaffian4 w 0 1 2 4),
    a * s (bitLabel (complement 4)) - pfaffian4 w 0 1 2 3]

private def directionCandidate (s : Spinors F 5) (d : Fin 5 → F) : Vectors F 5 :=
  fun i => (s (bitLabel 0) * d i, -∑ j, d j * bivector s j i)

private def candidate (s : Spinors F 5) : Vectors F 5 :=
  directionCandidate s (dualFour s)

private theorem zero_of_grade {s : Spinors F 5} (hs : grading 5 s = s)
    (m : Fin 32) (hm : parity 5 (bitLabel m) = true) [Invertible (2 : F)] :
    s (bitLabel m) = 0 := by
  have h := congrFun hs (bitLabel m)
  change (if parity 5 (bitLabel m) then -s (bitLabel m) else s (bitLabel m)) = s (bitLabel m) at h
  rw [hm, if_pos rfl] at h
  have ht : (2 : F) * s (bitLabel m) = 0 := by linear_combination -h
  exact (mul_eq_zero.mp ht).resolve_left (Invertible.ne_zero _)

set_option maxHeartbeats 2000000 in
private theorem action_candidate [Invertible (2 : F)] {s : Spinors F 5}
    (hs : grading 5 s = s) : action 5 (candidate s) s = 0 := by
  funext t
  obtain ⟨m, rfl⟩ := bitLabel_surjective t
  rw [action_apply]
  simp only [flipBit_label, Pi.zero_apply]
  fin_cases m <;>
    simp +decide [Fin.sum_univ_succ, exteriorSign, candidate,
      directionCandidate, dualFour, bivector, complement, pfaffian4, flippedLabel, bitLabel] <;>
    (try simp (disch := decide) only [zero_of_grade hs, mul_zero, add_zero, zero_add]) <;>
    ring

private def complementaryPfaffian (s : Spinors F 5) : Fin 5 → F :=
  let w := bivector s
  ![pfaffian4 w 1 2 3 4, pfaffian4 w 0 2 3 4, pfaffian4 w 0 1 3 4,
    pfaffian4 w 0 1 2 4, pfaffian4 w 0 1 2 3]

private theorem four_eq_of_dualFour_eq_zero {s : Spinors F 5} (ha : s (bitLabel 0) ≠ 0)
    (h : dualFour s = 0) (i : Fin 5) :
    s (bitLabel (complement i)) = complementaryPfaffian s i / s (bitLabel 0) := by
  apply (eq_div_iff ha).mpr
  have hi := congrFun h i
  fin_cases i <;>
    simp [dualFour, complementaryPfaffian, sub_eq_zero, mul_comm] at hi ⊢ <;>
    first | exact hi | exact hi.symm

set_option maxHeartbeats 2000000 in
private theorem action_direction_pure [Invertible (2 : F)] {s : Spinors F 5}
    (hs : grading 5 s = s) (ha : s (bitLabel 0) ≠ 0) (h : dualFour s = 0) :
    action 5 (directionCandidate s (Pi.single 0 1)) s = 0 := by
  have h1 := four_eq_of_dualFour_eq_zero ha h 1
  have h2 := four_eq_of_dualFour_eq_zero ha h 2
  have h3 := four_eq_of_dualFour_eq_zero ha h 3
  have h4 := four_eq_of_dualFour_eq_zero ha h 4
  simp [complement, flippedLabel, complementaryPfaffian, bivector, pfaffian4] at h1 h2 h3 h4
  funext t
  obtain ⟨m, rfl⟩ := bitLabel_surjective t
  rw [action_apply]
  simp only [flipBit_label, Pi.zero_apply]
  fin_cases m <;>
    simp +decide [Fin.sum_univ_succ, exteriorSign, directionCandidate,
      Pi.single_apply, bivector, flippedLabel, bitLabel] <;>
    (try simp (disch := decide) only [zero_of_grade hs, h1, h2, h3, h4, mul_zero, add_zero,
      zero_add]) <;>
    (try field_simp [ha]) <;> first | exact Or.inr trivial | ring

/-- A half-spinor in the chart with nonzero scalar coordinate has a
nonzero annihilating vector. -/
theorem exists_annihilator_of_scalar_ne_zero [Invertible (2 : F)] {s : Spinors F 5}
    (hs : grading 5 s = s) (ha : s (bitLabel 0) ≠ 0) :
    ∃ v : Vectors F 5, v ≠ 0 ∧ action 5 v s = 0 := by
  by_cases h : dualFour s = 0
  · refine ⟨directionCandidate s (Pi.single 0 1), ?_, action_direction_pure hs ha h⟩
    intro hv
    apply ha
    simpa [directionCandidate] using congrArg (fun v : Vectors F 5 => (v 0).1) hv
  · refine ⟨candidate s, ?_, action_candidate hs⟩
    intro hv
    apply h
    funext i
    have hi : s (bitLabel 0) * dualFour s i = 0 :=
      congrArg (fun v : Vectors F 5 => (v i).1) hv
    exact (mul_eq_zero.mp hi).resolve_left ha

private def unitVector (i : Fin 5) : Vectors F 5 := Pi.single i (1, 1)

private theorem action_unitVector (i : Fin 5) (s : Spinors F 5) (m : Fin 32) :
    action 5 (unitVector i) s (bitLabel m) =
      exteriorSign 5 i (bitLabel m) * s (bitLabel (flippedLabel i m)) := by
  rw [action_apply, Finset.sum_eq_single i]
  · simp only [unitVector, Pi.single_eq_same, ite_self, mul_one, flipBit_label]
  · intro j _ hj
    simp [unitVector, Pi.single_eq_of_ne hj]
  · simp

private theorem exteriorSign_ne_zero (n : ℕ) (i : Fin n) (t : Fin n → Bool) :
    (exteriorSign n i t : F) ≠ 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact one_ne_zero
    · cases h : t 0 <;> simp [exteriorSign, h, ih]

private theorem unitVector_norm (i : Fin 5) :
    PfTenKNWittSplitting.hyperbolicSum F 5 (unitVector i) = 1 := by
  simp only [PfTenKNWittSplitting.hyperbolicSum, QuadraticMap.pi_apply,
    PfTenKNWittSplitting.hyperbolicPlane_apply]
  rw [Finset.sum_eq_single i]
  · simp [unitVector]
  · intro j _ hj
    simp [unitVector, Pi.single_eq_of_ne hj]
  · simp

private theorem flippedLabel_involutive (i : Fin 5) (m : Fin 32) :
    flippedLabel i (flippedLabel i m) = m := by
  decide +revert

private theorem exists_lowering_bit (m : Fin 32) (hm : m ≠ 0) :
    ∃ i : Fin 5, (flippedLabel i m).val < m.val := by
  decide +revert

private theorem exists_annihilator_of_nonzero_coordinate [Invertible (2 : F)]
    {s : Spinors F 5} (hs : grading 5 s = s ∨ grading 5 s = -s)
    (m : Fin 32) (hm : s (bitLabel m) ≠ 0) :
    ∃ v : Vectors F 5, v ≠ 0 ∧ action 5 v s = 0 := by
  by_cases hz : m = 0
  · subst m
    apply exists_annihilator_of_scalar_ne_zero _ hm
    rcases hs with hs | hs
    · exact hs
    · have h := congrFun hs (bitLabel 0)
      change s (bitLabel 0) = -s (bitLabel 0) at h
      have ht : (2 : F) * s (bitLabel 0) = 0 := by linear_combination h
      exact False.elim (mul_ne_zero (Invertible.ne_zero _) hm ht)
  · obtain ⟨i, hi⟩ := exists_lowering_bit m hz
    let s' := action 5 (unitVector i) s
    have hg : grading 5 s' = s' ∨ grading 5 s' = -s' := by
      change grading 5 (action 5 (unitVector i) s) = s' ∨
        grading 5 (action 5 (unitVector i) s) = -s'
      rw [grading_action]
      rcases hs with hs | hs
      · exact Or.inr (by rw [hs])
      · left
        have hn := (vectorAction 5 (unitVector (F := F) i)).map_neg s
        change action 5 (unitVector i) (-s) = -s' at hn
        rw [hs, hn, neg_neg]
    have hne : s' (bitLabel (flippedLabel i m)) ≠ 0 := by
      change action 5 (unitVector i) s (bitLabel (flippedLabel i m)) ≠ 0
      rw [action_unitVector, flippedLabel_involutive]
      exact mul_ne_zero (exteriorSign_ne_zero _ _ _) hm
    obtain ⟨v, hv, h⟩ := exists_annihilator_of_nonzero_coordinate hg (flippedLabel i m) hne
    exact exists_annihilator_of_unit_action (unitVector_norm i) hv h
termination_by m.val

/-- Every nonzero half-spinor for five hyperbolic pairs has a
nonzero annihilating vector, for either chirality. -/
theorem exists_annihilator [Invertible (2 : F)] {s : Spinors F 5} (hs : s ≠ 0)
    (hg : grading 5 s = s ∨ grading 5 s = -s) :
    ∃ v : Vectors F 5, v ≠ 0 ∧ action 5 v s = 0 := by
  have h : ∃ m : Fin 32, s (bitLabel m) ≠ 0 := by
    by_contra! hall
    apply hs
    funext t
    obtain ⟨m, rfl⟩ := bitLabel_surjective t
    exact hall m
  obtain ⟨m, hm⟩ := h
  exact exists_annihilator_of_nonzero_coordinate hg m hm

end PfTenKNFivePairs

#print axioms PfTenKNFivePairs.exists_annihilator


