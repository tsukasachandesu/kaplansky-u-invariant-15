import H4EulerGroundEven
import H4A3Euler
import H4A3LocalFrames

/-!
# 分裂前の商束の最高次数

十五個の座標のうち十四個が消えれば、対角形式によって残りも消える。
したがって超平面の十四乗は整数係数で零であり、
商束作用と補正した作用はどの拡大体でも第八次までで終わる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.LM.BaseChange
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground.Split
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000

attribute [local instance] noethStage stageIntegral rootsChar

open H4.Generic.IncidenceChart H4.Stacks433.Homogeneous
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Eighth.ComplexModel.Coordinates
open H4.Stacks433.EulerGeometry.Projective

variable {F : Type} [Field F] (f : K₀ →+* F)
local instance : AlgebraicGeometry.IsNoetherian (bundle f).Y :=
  source_noetherian _ (bundle f)

theorem cover (x : (bundle f).Y) : ∃ i : Fin 14, val (axis f i.succ) x ≠ 0 := by
  by_contra! z
  have e := axes_equation f x
  rw [Fin.sum_univ_succ] at e
  have b : val (axis f 0) x = 0 := by
    simp only [z,zero_pow (by decide : 2 ≠ 0),mul_zero,Finset.sum_const_zero,add_zero] at e
    have ne := (map_ne_zero_iff _ (valueAt (scalar f) x).injective).mpr (coeff_ne f 0)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left ne)
  obtain ⟨i,hi⟩ := axes_nonzero f x
  cases i using Fin.cases with
  | zero => exact hi b
  | succ i => exact hi (z i)

theorem fourteenth (m : ℤ) :
    letI := charZero_stage f
    c₁ (bundle f) m (hyperplane f) ^ 14 = 0 := by
  have := charZero_stage f
  let L := Work.T04.asLine (frame f)
  let u (i : Fin 14) := axis f i.succ
  have e := H4.Stacks433.Euler.no_common_zero (bundle f).qp (fun _ : Fin 14 => L)
    (fun i => (u i).eqn) (fun i => section_line (u i)) m (List.finRange 14)
    (by
      intro x
      obtain ⟨i,hi⟩ := cover f x
      exact ⟨i,List.mem_finRange i,(nz _ _).mp hi⟩)
  rw [first_eq,← Work.T04.first_asLine]
  change Work.T06.first L (bundle f).qp m ^ 14 = 0
  simpa only [H4.Stacks433.Euler.word,List.map_const',List.length_finRange,
    List.prod_replicate] using e

#print axioms cover
#print axioms fourteenth

theorem hyper_zero (m : ℤ) {n : ℕ} (hn : 14 ≤ n) :
    letI := charZero_stage f
    c₁ (bundle f) m (hyperplane f) ^ n = 0 := by
  have := charZero_stage f
  rw [← Nat.add_sub_of_le hn,pow_add,fourteenth,zero_mul]

theorem values_zero (m : ℤ) {n : ℕ} (hn : 14 ≤ n) (x : CH (model f) m) :
    letI := charZero_stage f
    cutValue m (bundle f) (hyperplane f) n x = 0 := by
  have := charZero_stage f
  dsimp only [cutValue]
  rw [hyper_zero f m hn,hyper_zero f m (n:=n+3) (by omega),hyper_zero f m (n:=n+6) (by omega)]
  simp

theorem coefficients_zero {i : ℕ} (hi : 9 ≤ i) (x : CH (model f) 0) :
    (Q f i x,firstPolynomial (action f) i x,secondPolynomial 5 (action f) i x) = 0 := by
  have := charZero_stage f
  rw [← field_integral,values_zero f _ (by omega)]

theorem quotient_stop {i : ℕ} (hi : 9 ≤ i) : Q f i = 0 :=
  AddMonoidHom.ext fun x => congrArg Prod.fst (coefficients_zero f hi x)

theorem corrected_stop {n : ℕ} (hn : 14 ≤ n) : sectionOp f n = 0 := by
  have := charZero_stage f
  have e : H (c₁ (bundle f) 8 (hyperplane f)) ^ n = 0 := by
    apply AddMonoidHom.ext
    intro z
    rw [Cuts.cut_power,hyper_zero f 8 hn,hyper_zero f 8 (n:=n+3) (by omega),
      hyper_zero f 8 (n:=n+6) (by omega)]
    simp
  rw [sectionOp,cuts,e]
  exact AddMonoidHom.ext fun _ => map_zero
    (Work.T06.send (chernData (Cotangent.models (Family.proj f))) (bundle f))

#print axioms values_zero
#print axioms coefficients_zero
#print axioms quotient_stop
#print axioms corrected_stop

end H4.Stacks433.Two.Ground.Split
end
