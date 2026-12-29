import H4Work10CoordinatesFinite
import H4Work04Chern

/-! # 代数拡大で分裂する素サイクルの第一 Chern 切断
一つの特殊化の余長を、特殊化先の上にある点で枝別に足し戻す。
作用を Chow 群に降ろす前の整数サイクルの等式を扱う。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange H4.Etale
namespace H4.Work.T10
open scoped Classical
open H4.LM (Z)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 880000

variable {X W : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian W] (p : W ⟶ X) (L : Frames X)

section
variable [∀ x, T1Space (p.fiber x)]

omit [AlgebraicGeometry.IsNoetherian X] in
theorem branch_frame {x : X} {s t : W} (hs : p s = x) (h : p t ⋖ x)
    (a b : LocalRing (p t)) (ha : IsUnit (germ h.1.le a)) (hb : IsUnit (germ h.1.le b))
    (he : germ h.1.le a - L.ratioGerm h.1.le * germ h.1.le b ∈ maximalIdeal (LocalRing x)) :
    (L.pull p).frameCycle s t =
      term t (closedStalk p t a) s - term t (closedStalk p t b) s := by
  subst x
  by_cases sp : s ⤳ t
  · have cov := above_cover p h sp rfl
    have nat (a) : closedStalk p s (germ h.1.le a) = germ sp (closedStalk p t a) :=
      p.stalkSpecializes_stalkMap_apply s t sp a
    have ua : IsUnit (germ sp (closedStalk p t a)) := (nat a) ▸ ha.map (closedStalk p s)
    have ub : IsUnit (germ sp (closedStalk p t b)) := (nat b) ▸ hb.map (closedStalk p s)
    rw [Frames.frameAt _ cov,term,dif_pos sp,term,dif_pos sp]
    apply order_unique sp (ordAt_spec cov _)
    refine ⟨_,_,_,_,ua,ub,?_,(ENat.natCast_toNat (colength_finite cov ua)).symm,
      (ENat.natCast_toNat (colength_finite cov ub)).symm,rfl⟩
    rw [Frames.pull_ratio,← nat,← nat,← map_mul,← map_sub]
    change ¬ IsUnit (closedStalk p s _)
    rw [isUnit_map_iff]
    exact he
  · rw [Frames.frameAway _ (fun c => sp c.1.le),term,dif_neg sp,term,dif_neg sp,sub_zero]

variable [Flat p] [GeometricallyReduced p]

theorem frame_sum (cover : ∀ ⦃t s : W⦄, t ⋖ s → p t ⋖ p s) (x : X) :
    pullCycle p (L.frameCycle x) = ∑ s ∈ lifts p x, (L.pull p).frameCycle s := by
  ext t
  rw [pull_at,Finsupp.finsetSum_apply]
  by_cases h : p t ⋖ x
  · rw [L.frameAt h]
    obtain ⟨a,b,m,n,ha,hb,eq,ea,eb,e⟩ := ordAt_spec h (L.ratioUnit h.1.le)
    have va := colength_sum p h a ha
    have vb := colength_sum p h b hb
    rw [ea,ENat.toNat_natCast] at va
    rw [eb,ENat.toNat_natCast] at vb
    rw [e,va,vb,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s hs =>
      (branch_frame p L ((mem_lifts p _).mp hs) h a b ha hb eq).symm
  · rw [L.frameAway h]
    symm
    refine Finset.sum_eq_zero fun s hs => Frames.frameAway _ ?_
    intro c
    apply h
    rw [← (mem_lifts p _).mp hs]
    exact cover c

end

def cutCycle (L : Frames X) : Z X →+ Z X := linear L.frameCycle

theorem cut_single (x : X) (n : ℤ) :
    cutCycle L (Finsupp.single x n) = n • L.frameCycle x := linear_single ..

def PreservesCut (p : W ⟶ X) : Prop := ∀ (L : Frames X) (z : Z X),
  pullCycle p (cutCycle L z) = cutCycle (L.pull p) (pullCycle p z)

theorem algebraic_cuts [Flat p] [IsIntegralHom p] [GeometricallyReduced p]
    {K : Type} [Field K] (π : W ⟶ Spec (.of K)) [LocallyOfFiniteType π] :
    PreservesCut p := by
  have := integral_fiber p
  intro M z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | single x n =>
    rw [cut_single,map_zsmul,frame_sum p M (fun _ _ => finite_cover_step p π),
      pull_single,map_zsmul]
    have decomp : components (p ⁻¹' closure {x}) = ∑ s ∈ lifts p x, Finsupp.single s (1:ℤ) := by
      conv => lhs; rw [← Finsupp.sum_single (components (p ⁻¹' closure {x}))]
      apply Finset.sum_congr rfl
      intro s hs
      rw [components_at,if_pos ((mem_lifts p _).mp hs)]
    rw [decomp,map_sum]
    simp only [cut_single,one_zsmul]

#print axioms algebraic_cuts
end H4.Work.T10
end
