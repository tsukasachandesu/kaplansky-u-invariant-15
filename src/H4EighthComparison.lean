import H4EighthIntegral
import H4EighthComplex
import H4EighthModels

/-! # 共通複素模型で一つの超平面冪から全行の一次漸化式を得る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15 Kaplansky
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Generic.Cycles.Low
open H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T05.OnFiber.Projective
open H4.FlagTests H4.LM.Truncated H4.Work.T09 H4.Work.T10
open H4.Work.T05.Weight H4.Work.T09.Direct H4.Work.T09.GrNumbers H4.Work.T17
open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 640000
attribute [local instance] integral_model model_noetherian

local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth fieldMap

local instance flatZero' : Flat π₀ :=
  Compactification.Chart.flat (i:=0) (a:=H4.Work.T05.start) firstStage (by decide)
local instance integralZero' : GeometricallyIntegral π₀ :=
  Compactification.Chart.integral (i:=0) (a:=H4.Work.T05.start) firstStage (by decide)

private theorem lift_eq : firstGeometry.data.L = geoPull π₀ := by
  apply ext_prime
  intro x
  change liftWhole (i:=0) firstStage (by decide) firstGeometry.lift (prime 0 x) = _
  rw [liftWhole,descend_prime]
  exact (congrArg (prime 0) (whole_lift (i:=0) firstStage (by decide) x)).trans
    (geoPull_prime π₀ x).symm

variable (τ : Symmetric.F →+* ℂ)

/-- 第 8 次にも追加の比較を要求しない。 -/
theorem quotient_change (j : ℕ) (x : CH Gr.fiber 0) :
    fromGeneric τ 0 (quotientChern (chern sixChern) j x) =
      Q τ j (fromGeneric τ 0 x) := by
  rw [quotient_eq_segre]
  change fromGeneric τ 0 (firstGeometry.data.push
    ((firstGeometry.data.H ^ (6+j)) (firstGeometry.data.L x))) = _
  rw [lift_eq]
  exact change_segre τ j x

/-- 共通模型の一次作用は第 0 段の第 7 冪の順像で固定する。 -/
def normalized (E : ℕ → AddMonoid.End (CH (Target τ) 0)) (n : ℕ) :
    AddMonoid.End (CH (Target τ) 0) := if n = 1 then Q τ 1 else E n

/-- 射影閉包上の第 8 冪の順像が偶数であるという一つの条件。 -/
def evenCut : Prop := ∀ v, reduce 2 (push τ ((H τ ^ 8) v)) = 0

theorem high (h : evenCut τ) (j : ℕ) (hj : 2 ≤ j) (x : CH (Target τ) 0) :
    reduce 2 (Q τ j x) = 0 := by
  unfold Q
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,show 6+j = 8+(j-2) by omega,pow_add]
  exact h ((H τ ^ (j-2)) (lift τ x))

variable {τ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    (S : Sweeps τ (normalized τ E))

private theorem first_compat (τ : Symmetric.F →+* ℂ)
    (E : ℕ → AddMonoid.End (CH (Target τ) 0)) {n : ℕ} {y : CH P 0}
    (gy : y ∈ degree P 0 n) :
    shift (grading τ) (normalized τ E) 1 (fromGeneric τ 0 y) =
      fromGeneric τ 0 (quotientChern (chern sixChern) 1 y) := by
  have gq : quotientChern (chern sixChern) 1 y ∈ degree P 0 (n+1) :=
    inverse_closed (U:=chern sixChern) (degree P 0) (fun j _ _ => shift_mem OnFiber.uniform sixChern j) 1 _ _ gy
  have e : normalized τ E 1 (fromGeneric τ 0 y) =
      fromGeneric τ 0 (quotientChern (chern sixChern) 1 y) := (quotient_change τ 1 y).symm
  rw [shift_apply _ _ _ (fromGeneric_degree (τ:=τ) gy),e]
  exact projectCH_fix _ (fromGeneric_degree (τ:=τ) gq)

theorem line_of_cut (h : evenCut τ) :
    LineStep (chern sixChern) (fromGeneric τ 0) S := by
  intro a b hb B n p _ bound x hx
  let u := chern sixChern
  let m := (reduce 2).comp (B.move.comp (fromGeneric τ 0))
  have e := congrArg m (inverse_coeff u (p+1) (by omega) x)
  rw [map_add,map_sum,map_zero] at e
  have kill (j : ℕ) (_ : j ∈ Finset.range (p+1)) (hj : j ≠ 0) :
      m (quotientChern u (j+1) (rankSix u (p+1-(j+1)) x)) = 0 := by
    let z := rankSix u (p+1-(j+1)) x
    change reduce 2 (B.move (fromGeneric τ 0 (quotientChern (chern sixChern) (j+1) z))) = 0
    rw [quotient_change]
    have van := (high τ h (j+1) (by omega) (fromGeneric τ 0 z)).trans (map_zero (reduce 2)).symm
    simpa only [map_zero] using Parity.mod_map B.move van
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) kill,Nat.add_sub_cancel] at e
  let y := rankSix u p x
  have gy : y ∈ degree P 0 (n+p) := by
    by_cases hp : p = 0
    · subst p
      exact Parity.products_degree sixChern n (AddSubgroup.subset_closure hx)
    exact Parity.products_degree sixChern _ (AddSubgroup.subset_closure
      (Word.mul p (by omega) hx))
  have firstEq := B.chernBelow (n+p) 0 (by decide) (by omega) _ (fromGeneric_degree (τ:=τ) gy)
  rw [if_pos rfl,one_smul,Nat.zero_add,first_compat τ E gy] at firstEq
  rw [← firstEq]
  exact e

theorem fifteen_of_cut (h : evenCut τ)
    (two : TwoTests (readTests _ (even_of_line (line_of_cut S h))) (towerTerms (RingHom.id K₀)))
    (five : FiveTest (readTests _ (even_of_line (line_of_cut S h))) (towerTerms (RingHom.id K₀)))
    (pres : Preservation @towerTerms S.moments.tests) : KaplanskyUInvariant.IsUInvariant 15 :=
  fifteen_of_line (line_of_cut S h) two five pres

#print axioms fifteen_of_cut
#print axioms quotient_change
#print axioms high
#print axioms line_of_cut
end H4.Stacks433.Eighth.ComplexModel
end
