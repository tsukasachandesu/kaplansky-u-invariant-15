import H4EulerGroundEven

/-! # 残余の二次形式と双曲対を剰余体に移す -/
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

abbrev Lin (F : Type) [Field F] := (V → F) →ₗ[F] F

def vec (F : Type) [Field F] (i : V) : V → F :=
  fun j => if i = j then 1 else 0

def extend (b : F →+* K) (u : Lin F) : Lin K :=
  ∑ i, b (u (vec F i)) • LinearMap.proj i

theorem extend_apply (b : F →+* K) (u : Lin F) (x : V → K) :
    extend b u x = ∑ i, b (u (vec F i)) * x i := by
  simp [extend,LinearMap.sum_apply]

theorem extend_map (b : F →+* K) (u : Lin F) (x : V → F) :
    extend b u (b ∘ x) = b (u x) := by
  rw [extend_apply,LinearMap.pi_apply_eq_sum_univ u,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul,map_mul,mul_comm]; rfl

theorem lin_ext {M : Type} [AddCommGroup M] [Module K M] (b : F →+* K)
    (g h : (V → K) →ₗ[K] M) (e : ∀ x : V → F, g (b ∘ x) = h (b ∘ x)) : g = h := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.pi_apply_eq_sum_univ,LinearMap.pi_apply_eq_sum_univ h]
  refine Finset.sum_congr rfl fun i _ => congrArg (x i • ·) ?_
  have a : vec K i = b ∘ vec F i := by
    ext j
    simp [vec,apply_ite b]
  change g (vec K i) = h (vec K i)
  rw [a,e]

open QuadraticMap in
theorem quad_ext [CharZero K] (b : F →+* K) {q q' : QuadraticForm K (V → K)}
    (h : ∀ x : V → F, q (b ∘ x) = q' (b ∘ x)) : q = q' := by
  apply polarBilin_injective (isUnit_iff_ne_zero.mpr two_ne_zero)
  apply lin_ext b
  intro x
  apply lin_ext b
  intro y
  have t : b ∘ x + b ∘ y = b ∘ (x + y) := funext fun _ => (map_add _ _ _).symm
  rw [polarBilin_apply_apply,polarBilin_apply_apply,polar,polar,t,h,h,h]

#print axioms quad_ext

end H4.Stacks433.Two.Ground.Rational
end
