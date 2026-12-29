import H4Eq10Reduced
import Mathlib.Algebra.Polynomial.Roots

/-! # 全成分で一斉に可逆な一次結合 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)} {L : Line X}
    {d : Fin 8 → k} {a : Axis → Values X} {i : Y ⟶ X}
open EulerGeometry.Spread Transverse
variable {c : Fin 3 → k}
open LocalCut Hironaka H4.Work.T17 H4.LM.BaseChange
open scoped Classical
open H4.Work.T06
variable {ι : Type} {P : Scheme.{0}} {q : P ⟶ Spec (.of k)}
section
open Polynomial

theorem finitely_bad {F : Type} [Field F] (f : k →+* F) (x : Fin 4 → F)
    (u : ∃ i, x i ≠ 0) :
    {t : k | x 0 + ∑ j : Fin 3, f (t ^ j.succ.val) * x j.succ = 0}.Finite := by
  let A : Polynomial F := ∑ j, C (x j) * Polynomial.X ^ j.val
  have ne : A ≠ 0 := by
    obtain ⟨i,hi⟩ := u
    have eq : A.coeff i.val = x i := by
      simp [A,finsetSum_coeff,Fin.val_inj]
    intro h
    exact hi (by rw [← eq,h,coeff_zero])
  apply ((finite_setOfPred_isRoot ne).preimage f.injective.injOn).subset
  intro t ht
  change x 0 + ∑ j : Fin 3, f (t ^ j.succ.val) * x j.succ = 0 at ht
  change A.eval (f t) = 0
  simp only [A,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [Fin.sum_univ_succ]
  simpa [mul_comm] using ht
end

def pivot (p : X ⟶ Spec (.of k)) (a : Axis → Values X) (b : Fin 3 → k) : Values X :=
  fun z => a (ax 0) z + ∑ j, κ p z (b j) * a (ax j.succ) z

theorem common_pivot [Infinite k] (h : Grid p L d a) (F : Finset X)
    (hz : ∀ z ∈ F, z ∈ locus (planeEq a)) :
    ∃ b, ∀ z ∈ F, IsUnit (pivot p a b z) := by
  let bad (z : X) := {t : k | ¬ IsUnit (pivot p a (fun j => t ^ j.succ.val) z)}
  have hf (z : X) (hz' : z ∈ F) : (bad z).Finite := by
    let r := IsLocalRing.residue (LocalRing z)
    obtain ⟨j,hj⟩ := h.pivot (hz z hz')
    apply (finitely_bad (r.comp (κ p z)) (fun i => r (a (ax i) z))
      ⟨j,(residue_ne_zero_iff_isUnit _).mpr hj⟩).subset
    intro t ht
    change ¬ IsUnit _ at ht
    rw [← residue_ne_zero_iff_isUnit,not_ne_iff,pivot,map_add,map_sum] at ht
    simp only [map_mul] at ht
    exact ht
  obtain ⟨t,ht⟩ := (F.finite_toSet.biUnion hf).exists_notMem
  exact ⟨fun j => t ^ j.succ.val,fun z hz => by
    by_contra hbad
    exact ht (Set.mem_biUnion hz hbad)⟩

#print axioms common_pivot
end H4.Stacks433.Eq10
end
