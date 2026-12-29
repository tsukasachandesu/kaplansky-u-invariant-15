import H4SeedGrFiberCap

/-!
# 一般ファイバー上の無限遠の切断の係数

X₀ の切断のうち D 上の成分を取り、一般ファイバーに残る各係数を
実際の余長で計算する。境界への持ち上げの選択には依存しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.Work.T05.Infinity
open Compactification (closure projective affine whole O1 hyperplane)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)
  {D : Scheme.{0}} [IsIntegral D] (r : D ⟶ z.Y) [IsClosedImmersion r]

open Compactification (X0)

omit [IsClosedImmersion r] in
theorem whole_unit :
    IsUnit ((X0 z).eqn (whole z hi (r (genericPoint D)))) := by
  have := (rankTotal z hi).integral
  exact Compactification.unit_affine z _ ⟨liftPoint (q i z) (r (genericPoint D)),rfl⟩

def firstCycle : H4.Generic.Cycles.Cycle (total r (p z)) :=
  Finsupp.comapDomain.addMonoidHom (toClosure z r).isEmbedding.injective
    ((X0 z).data _ (whole_unit z hi r)).cycle

theorem firstCycle_push :
    closedCycle (toClosure z r) (firstCycle z hi r) =
      ((X0 z).data _ (whole_unit z hi r)).cycle := by
  let x := r (genericPoint D)
  let A := (X0 z).data _ (whole_unit z hi r)
  ext w
  by_cases h : w ∈ Set.range (toClosure z r)
  · obtain ⟨t,rfl⟩ := h
    rw [closedCycle_apply]; rfl
  rw [closedCycle_outside _ _ _ h]
  change 0 = A.cycle w
  by_cases hw : w ⋖ whole z hi x
  · have inside : w ∈ Set.range (affine z) := by
      by_contra bad
      obtain ⟨t,rfl⟩ := (Compactification.outside_iff z w).mp bad
      have le : projective z (edge z t) ≤ projective z (whole z hi x) :=
        Specializes.map hw.1.le (projective z).continuous
      rw [Compactification.whole_over] at le
      have hit : t ∈ Set.range (jD z r) := by
        rw [jD,Scheme.Pullback.range_snd]
        exact closed_specializations r (x:=genericPoint D) le
      obtain ⟨u,rfl⟩ := hit
      exact h ⟨u,rfl⟩
    have one : Ideal.span {A.eqn w} = ⊤ :=
      Ideal.span_singleton_eq_top.mpr (Compactification.unit_affine z _ inside)
    rw [A.atPoint hw]
    simp [colength,one]
  · exact (A.away hw).symm

theorem firstCycle_into (qp : H4.LM.QuasiProjective (Compactification.baseMapToField z))
    (kill : Kills (vertical z hi)) :
    intoClosure (edge z) (p z) r (cl 0 (firstCycle z hi r)) =
      hyperplane z qp (liftWhole z hi kill (prime 0 (r (genericPoint D)))) := by
  rw [liftWhole,descend_prime,vertical,hyperplane,H4.Work.T04.first_prime,
    ← (O1 z).firstPrime_eq 0 (X0 z) (whole_unit z hi r),
    intoClosure,AddMonoidHom.comp_apply,← closedPush_comp]
  exact (closedPush_mk (toClosure z r) 0 (firstCycle z hi r)).trans
    (congrArg (cl 0) (firstCycle_push z hi r))

theorem firstCycle_at (y : H4.Generic.Cycles.fiber r (p z)) :
    restrict r (p z) (firstCycle z hi r) y =
      H4.Work.T04.Surface.coefficient ((X0 z).eqn (atGeneric z r y))
        (whole z hi (r (genericPoint D))) := by
  let A := (X0 z).data _ (whole_unit z hi r)
  change A.cycle (atGeneric z r y) = _
  rw [H4.Work.T04.Surface.coefficient]
  split
  · exact A.atPoint ‹_›
  · exact A.away ‹_›

#print axioms firstCycle_into
#print axioms firstCycle_at
end H4.Work.T05.OnFiber.Projective
end
