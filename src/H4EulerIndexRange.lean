import H4EulerIndexFive

/-!
# 余次元 8 の交点次数の像

塔の到達体で起こる値域は 64ℤ または 32ℤ だけである。
後者を検出するには既約な閉部分多様体を一つ調べれば足りる。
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

open PointCut H4.Work.T09 Direct TopNumbers H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.Eighth.ComplexModel H4.Initial Kaplansky
variable {f : K₀ →+* F}
open H4.Work.T17 H4.FlagTests H4.Orthogonal H4.Orthogonal.BigCell
open H4.LM.BaseChange
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)
open H4.Generic.Cycles.Low

def slice : CH (model f) 0 →+ ℤ := (fiveDegree f).comp (TopNumbers.select f 8)

theorem slice_fix {x : CH (model f) 0} (h : x ∈ degree (model f) 0 8) :
    slice f x = fiveDegree f x :=
  congrArg (fiveDegree f) (projectCH_fix _ h)

theorem slice_base (b : F →+* K) (x : CH (model f) 0) :
    slice (b.comp f) (baseRes f b 0 x) = slice f x := by
  rw [slice,AddMonoidHom.comp_apply,← select_base,five_base]
  rfl

theorem slice_eighth : slice f (Q f 8 (basePoint f)) = 64 := by
  rw [slice_fix,five_eighth]
  exact column_degree f 8

theorem slice_incidence (v : V → F) (hv : v ≠ 0) (iso : Diag (coeff f) v = 0) :
    slice f (incidence f v) = 32 := by
  rw [slice_fix,five_incidence f v hv iso]
  exact ⟨_,part_homogeneous 8 _,rfl⟩

theorem slice_tower (hist : Reached F f) (x : CH (model f) 0) :
    (32:ℤ) ∣ slice f x := five_tower f hist _

theorem slice_64 (n : ℤ) : (64:ℤ) * n ∈ (slice f).range := by
  refine ⟨n • Q f 8 (basePoint f),?_⟩
  rw [map_zsmul,slice_eighth,zsmul_eq_mul,Int.cast_id,mul_comm]

theorem slice_point (x : model f) (h : Order.coheight x ≠ 8) :
    slice f (prime 0 x) = 0 := by
  have hx : part 8 (Finsupp.single x (1:ℤ) : Cycles.Cycle (model f)) = 0 := by
    ext y
    rw [part_apply]
    by_cases e : y = x
    · subst y
      simp [h]
    simp [Finsupp.single_eq_of_ne e]
  change fiveDegree f (cl 0 (part 8 (Finsupp.single x 1))) = _
  rw [hx,map_zero,map_zero]

#print axioms slice_base
#print axioms slice_eighth
#print axioms slice_incidence
#print axioms slice_tower
#print axioms slice_point

theorem slice_primes :
    (∀ x : CH (model f) 0, (64:ℤ) ∣ slice f x) ↔
      ∀ y : model f, Order.coheight y = 8 → (64:ℤ) ∣ fiveDegree f (prime 0 y) := by
  constructor
  · intro h y hy
    rw [← slice_fix f (show prime 0 y ∈ degree (model f) 0 8 from
      ⟨_,single_hom (by simpa using hy),rfl⟩)]
    exact h _
  intro h x
  obtain ⟨z,rfl⟩ := cl_surj 0 x
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; exact dvd_zero _
  | add z w hz hw => rw [map_add,map_add]; exact dvd_add hz hw
  | single y n =>
    rw [cl_single,map_zsmul,zsmul_eq_mul]
    apply dvd_mul_of_dvd_right
    by_cases e : Order.coheight y = 8
    · rw [slice_fix f (show prime 0 y ∈ degree (model f) 0 8 from
        ⟨_,single_hom (by simpa using e),rfl⟩)]
      exact h y e
    rw [slice_point f y e]
    exact dvd_zero _

theorem slice_range (hist : Reached F f) :
    (∀ n : ℤ, n ∈ (slice f).range ↔ 64 ∣ n) ∨
    (∀ n : ℤ, n ∈ (slice f).range ↔ 32 ∣ n) := by
  by_cases h : ∀ x : CH (model f) 0, (64:ℤ) ∣ slice f x
  · left
    intro n
    exact ⟨by rintro ⟨x,rfl⟩; exact h x,by rintro ⟨m,rfl⟩; exact slice_64 f m⟩
  right
  push Not at h
  obtain ⟨x,hx⟩ := h
  have hd := slice_tower f hist x
  have hr : (32:ℤ) ∈ (slice f).range := by
    have e : slice f x - 64 * (slice f x / 64) = 32 := by omega
    rw [← e]
    exact (slice f).range.sub_mem ⟨x,rfl⟩ (slice_64 f _)
  intro n
  constructor
  · rintro ⟨x,rfl⟩
    exact slice_tower f hist x
  rintro ⟨m,rfl⟩
  rw [mul_comm]
  simpa only [zsmul_eq_mul,Int.cast_id] using (slice f).range.zsmul_mem hr m

#print axioms slice_primes
#print axioms slice_range

end H4.Stacks433.Two.Ground.Rational
end
