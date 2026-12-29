import H4Work10DegreePush
import OddFamilyAction
import FiberAction

/-! # 全等方枠の次元から閉点次数に強制される 2 の冪 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product
open Kap15 Kap15.Index Kap15.Hilbert.OddSection Module
namespace H4.Work.T09.IndexDegree
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {F E : Type} [Field F] [CharZero F] [Field E]
    {m k h : ℕ} {a : Fin (2*m+1) → F}

def HasFrame (a : Fin (2*m+1) → F) (s : F →+* E) (k : ℕ) : Prop :=
  ∃ u : Fin k → Fin (2*m+1) → E, LinearIndependent E u ∧
    ∀ j l, (∑ i, s (a i) * u j i * u l i) = 0

theorem frame_dvd (ha : ∀ i, a i ≠ 0) (idx : IndexBound F h (OddEven a))
    (s : F →+* E) (frame : HasFrame a s k) (le : k ≤ m) :
    2^(h-(m-k)) ∣ fieldDegree s := by
  by_cases hz : fieldDegree s = 0
  · rw [hz]; exact dvd_zero _
  let := s.toAlgebra
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hz)
  obtain ⟨u,li,orth⟩ := frame
  obtain ⟨V,add,mod,finite,dim,⟨ρ⟩⟩ := family_rep (E:=E) ha u li
    (fun j => by simp only [pow_two,← mul_assoc]; exact orth j j)
    (fun j l _ => orth j l)
  let : Module F V := Module.compHom V s
  have : IsScalarTower F E V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : FiniteDimensional F V := Module.Finite.trans E V
  let : Algebra F (End E V) := Algebra.compHom _ (algebraMap F E)
  let r : End E V →ₐ[F] End F V := {
    toFun := fun w => w.restrictScalars F
    map_one' := rfl
    map_zero' := rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  have dv := idx.action_dvd (cliffordEven_finrank_and_center a ha).2.1 (r.comp ρ)
  have hd : finrank E V = 2^(2*m-k) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k)
    rw [dim,← pow_add,show k+(2*m-k)=2*m by omega,pow_mul]
    rfl
  rw [← finrank_mul_finrank F E V,hd] at dv
  by_cases hle : h ≤ m-k
  · rw [Nat.sub_eq_zero_of_le hle,pow_zero]; exact one_dvd _
  rw [show h+m = h-(m-k)+(2*m-k) by omega,pow_add] at dv
  exact (Nat.dvd_of_mul_dvd_mul_right (by positivity : 0 < 2^(2*m-k)) dv)

variable {X : Scheme.{0}} (q : X ⟶ Spec (.of F))

abbrev atPoint (x : X) := (Spec.preimage (X.fromSpecResidueField x ≫ₛ q)).hom

omit [CharZero F] in
theorem point_degree (x : X) : fieldDegree (atPoint q x) = residueDegree q x := by
  let j := X.fromSpecResidueField x
  let t := genericPoint (Spec (X.residueField x))
  have eq := Kap15.H4Coordinates.Cuts.Pencil.residue_degree_spec (atPoint q x) t
  change residueDegree (Spec.map (Spec.preimage (j ≫ₛ q))) t = _ at eq
  rw [Spec.map_preimage,residueDegree_comp,residueDegree_one j,mul_one] at eq
  simpa only [j,Scheme.fromSpecResidueField_apply] using eq.symm

theorem degree_dvd [IsProper q] (desc : DivisorCriterion q)
    (ha : ∀ i, a i ≠ 0) (idx : IndexBound F h (OddEven a))
    (le : k ≤ m) (frames : ∀ x : X, IsClosed ({x} : Set X) → HasFrame a (atPoint q x) k)
    (y : CH X 0) : (2 : ℤ)^(h-(m-k)) ∣ cycleDegree q desc y := by
  refine cycleDegree_dvd q desc _ (fun x hx => ?_) y
  have j := frame_dvd ha idx _ (frames x hx) le
  rw [point_degree] at j
  exact_mod_cast j

#print axioms degree_dvd
end H4.Work.T09.IndexDegree
end
