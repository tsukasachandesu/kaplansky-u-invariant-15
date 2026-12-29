import H4EulerIndexCut

/-!
# 部分分裂での商束作用の偶性

残余の対角成分を一つだけ残して切り、対角係数で片方の直線を調整する。
双曲対を一組取り出すたびに消滅の境界が一つ下がる。
-/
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

open H4.Stacks433.Eighth.ComplexModel.Coordinates (valueAt)
open H4.Work.T04.Hyperplane H4.Work.T06 H4.Stacks433.A3
open H4.Stacks433.EulerGeometry.Projective
variable (f : K₀ →+* F) {n m : ℕ}

def linearAxis (u : Lin F) : (frame f).Section :=
  weighted (fun i => Segre.read (Split.scalar f) (u (vec F i))) (axis f)

def atRay (x : (bundle f).Y) : V → kappa x := fun i => val (axis f i) x

theorem linear_val (u : Lin F) (x : (bundle f).Y) :
    val (linearAxis f u) x = extend (valueAt (Split.scalar f) x) u (atRay f x) := by
  rw [val,linearAxis,weighted_eqn,map_sum,extend_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; rfl

variable (p : Pairs (coeff f) m (n+1))

def adjusted (i : Fin (n+1)) : (frame f).Section :=
  linearAxis f ((p.d 0)⁻¹ • p.u i)

theorem adjusted_val (x : (bundle f).Y) (i : Fin (n+1)) :
    val (adjusted f p i) x = (valueAt (Split.scalar f) x (p.d 0))⁻¹ *
      val (linearAxis f (p.u i)) x := by
  rw [adjusted,linear_val,linear_val,extend_apply,extend_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply,smul_eq_mul,map_mul,map_inv₀,mul_assoc]

theorem ray_equation (x : (bundle f).Y)
    (hw : AllZero (fun i : Fin m => linearAxis f (p.z i.succ)) x) :
    dot (adjusted f p) (linearAxis f ∘ p.v) x + val (linearAxis f (p.z 0)) x ^ 2 = 0 := by
  have := charZero_stage f
  let b := valueAt (Split.scalar f) x
  have : CharZero (kappa x) := residue_char (Split.scalar f) x
  have e : Diag (b ∘ coeff f) (atRay f x) = 0 := by
    simpa only [Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul,
      Function.comp_apply,atRay,b,_root_.sq] using axes_equation f x
  rw [p.diagonal b,p.over_apply,Fin.sum_univ_succ] at e
  have h (i : Fin m) : extend b (p.z i.succ) (atRay f x) = 0 := (linear_val _ _ _).symm.trans (hw i)
  simp only [h,zero_pow (by decide : 2 ≠ 0),mul_zero,Finset.sum_const_zero,add_zero] at e
  have nz : b (p.d 0) ≠ 0 := (map_ne_zero_iff _ b.injective).mpr (p.hd 0)
  apply mul_left_cancel₀ nz
  rw [mul_zero,mul_add,dot,Finset.mul_sum,add_comm]
  simp only [adjusted_val,Function.comp_apply,linear_val,← mul_assoc]
  change b (p.d 0) * _ + ∑ i, b (p.d 0) * (b (p.d 0))⁻¹ * _ * _ = _
  simpa only [mul_inv_cancel₀ nz,one_mul] using e

#print axioms linear_val
#print axioms ray_equation


theorem ray_nonzero (x : (bundle f).Y)
    (hw : AllZero (fun i : Fin m => linearAxis f (p.z i.succ)) x)
    (hu : AllZero (adjusted f p) x) (hv : AllZero (linearAxis f ∘ p.v) x) :
    val (linearAxis f (p.z 0)) x ≠ 0 := by
  have := charZero_stage f
  let b := valueAt (Split.scalar f) x
  have : CharZero (kappa x) := residue_char (Split.scalar f) x
  intro h
  obtain ⟨j,hj⟩ := axes_nonzero f x
  apply hj
  suffices he : atRay f x = 0 from congrFun he j
  apply p.separate b (coeff_ne f)
  · intro i
    rw [← linear_val]
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact hw i
  · intro i
    have u := hu i
    rw [adjusted_val] at u
    rw [← linear_val]
    exact (mul_eq_zero.mp u).resolve_left (inv_ne_zero ((map_ne_zero_iff _ b.injective).mpr (p.hd 0)))
  intro i
  rw [← linear_val]
  exact hv i

local instance : AlgebraicGeometry.IsNoetherian (bundle f).Y := source_noetherian _ (bundle f)

include p in
theorem partial_power :
    letI := charZero_stage f
    c₁ (bundle f) 2 (hyperplane f) ^ (n+1+m) = 0 := by
  have := charZero_stage f
  rw [first_eq]
  exact after_residual (bundle f).qp (fun i : Fin m => linearAxis f (p.z i.succ))
    (adjusted f p) (linearAxis f ∘ p.v) (linearAxis f (p.z 0)) (ray_equation f p) (ray_nonzero f p)

include p in
theorem partial_even (i : ℕ) (hi : n+1+m ≤ 5+i) (x : CH (model f) 0) :
    reduce 2 (Q f i x) = 0 := by
  have := charZero_stage f
  rw [quotient_action,A3.act_reduce,segre _ _ (atlas f)]
  change sendAt 2 (bundle f) ((c₁ (bundle f) 2 (hyperplane f) ^ (5+i))
    (pullB (bundle f) 2 (reduce 2 x))) = 0
  rw [← Nat.add_sub_of_le hi,pow_add,partial_power f p,zero_mul,AddMonoidHom.zero_apply,map_zero]

#print axioms ray_nonzero
#print axioms partial_power
#print axioms partial_even

end H4.Stacks433.Two.Ground.Rational
end
