import H4EulerPlaneMoments
import H4LinesEquation
import H4TwoFirstWord

/-! # 通常の Grassmann 多様体の整数 Chow 群の全次数での生成

既に選んだ i 列の線形結合の閉部分を、射影閉包で測った Euler 類に
置き換える。六段でこれを反復し、商束の Chern 類の語まで戻す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.LM H4.Work.T04.Hyperplane H4.Work.T05 H4.Work.T06
open H4.Stacks433.Two.Six.Local
namespace H4.Stacks433.EulerGeometry.Grass
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
open H4.Stacks433.Two H4.LM.Truncated H4.Work.T09.Direct

namespace Slice
variable (i : I) (hi : i.val < 6) (a : Level i.val) [Smooth (ground a)]
    (q : QuasiProjective (ground a))

include q in
theorem affine_value (x : a.X) :
    letI : AlgebraicGeometry.IsNoetherian (Small i a.X) := noeth (proj a)
    closedPush (affine a).b 0 ((VectorSpaceStep.small_rank i a.X).pull (prime 0 x)) =
      (ambient_rank a.s i hi).pull
        (Moments.chern (S a q) (6-i.val) (prime 0 x)) := by
  have : AlgebraicGeometry.IsNoetherian (Small i a.X) := noeth (proj a)
  have : AlgebraicGeometry.IsNoetherian (projSpace a) := source_noetherian _ (domain a q)
  have : AlgebraicGeometry.IsNoetherian (domain a q).Y := source_noetherian _ (domain a q)
  obtain ⟨e,h,ep,⟨tr⟩,lift⟩ := closed_span a
  let v := closedPush e 0 (pullB (domain a q) 0 (prime 0 x))
  have hv := recover i hi a q (prime 0 x) v (fun t _ => span_moments a q e ep tr t _)
  refine Eq.trans ?_ hv
  unfold v
  have hp : (VectorSpaceStep.small_rank i a.X).pull (prime 0 x) =
      prime 0 (Flag.liftPoint (proj a) x) :=
    H4.Generic.Cycles.Frame.pull_prime (proj a) (Flag.conditions_of_geometricallyReduced _) x
  have hu : pullB (domain a q) 0 (prime 0 x) = prime 0 (Flag.liftPoint (snd a) x) :=
    flatPull_prime _ _ _
  rw [hp,hu]
  have hb : closedPush (affine a).b 0 (prime 0 (Flag.liftPoint (proj a) x)) =
      prime 0 ((affine a).b (Flag.liftPoint (proj a) x)) := closedPush_single ..
  have he : closedPush e 0 (prime 0 (Flag.liftPoint (snd a) x)) =
      prime 0 (e (Flag.liftPoint (snd a) x)) := closedPush_single ..
  rw [hb,he,lift,openChow_prime]

include q in
theorem euler [Smooth a.s.π] [GeometricallyIntegral a.s.π] :
    Work.T05.Euler Universal.sub i hi a := by
  intro z
  have ei : rankSix Universal.sub (Diagonal.codim i) =
      Moments.chern Universal.U (6-i.val) := by
    have hp := (Diagonal.codim_pos i).ne'
    have hl : Diagonal.codim i ≤ 6 := by rw [Diagonal.codim,if_pos hi]; omega
    rw [rankSix,if_neg hp,if_pos hl,Universal.recovered,rankSix,if_neg hp,if_pos hl,
      Diagonal.codim,if_pos hi]
  obtain ⟨x,_,_,hx⟩ := a.pulls z
  rw [ei,subbundle a q,hx]
  exact affine_value i hi a q x

end Slice

theorem formulas : Formulas Universal.sub := by
  intro i hi
  obtain ⟨sm,q⟩ := level_data i.val hi.le
  obtain ⟨hs,hg⟩ := level_projection i.val hi.le
  exact ⟨zero_section i hi _ q,fun _ _ h => Lines.Rays.C_degree _ h,
    Slice.euler i hi _ q⟩

theorem generated (d : ℕ) : degree Gr.scheme 0 d ≤ words Universal.U d := by
  rw [← Universal.quotient]
  exact Work.T05.generated formulas d

private theorem snoc (l : List ℕ) (j : ℕ) :
    applyList Universal.U (l ++ [j]) = Universal.U (j+1) * applyList Universal.U l := by
  induction l with
  | nil => simp [applyList]
  | cons _ _ ih => rw [List.cons_append,applyList,ih,applyList,mul_assoc]

theorem word_as_list {d : ℕ} {x : CH Gr.scheme 0} (hx : Word Universal.U d x) :
    ∃ l : List ℕ, l.sum+l.length = d ∧ listWord Universal.U l = x := by
  induction hx with
  | unit => exact ⟨[],rfl,rfl⟩
  | mul j hj _ ih =>
    obtain ⟨l,e,rfl⟩ := ih
    obtain _|j := j
    · omega
    refine ⟨l ++ [j],?_,?_⟩
    · simp only [List.sum_append,List.length_append,List.sum_singleton,List.length_singleton]
      omega
    · rw [listWord,listWord,Universal.shift_eq,snoc]
      rfl

/-- 計算に使う正規化済みの作用素の積による生成。
    順番の変更や整数 Chow 群の捩れなしは要求しない。 -/
theorem list_generated (d : ℕ) :
    degree Gr.scheme 0 d ≤ AddSubgroup.closure
      {x | ∃ l : List ℕ, l.sum+l.length = d ∧ listWord Universal.U l = x} :=
  (generated d).trans (AddSubgroup.closure_mono (fun _ h => word_as_list h))

#check Slice.euler
#check formulas
#check generated
#check list_generated
#print axioms Slice.euler
#print axioms formulas
#print axioms generated
#print axioms list_generated
end H4.Stacks433.EulerGeometry.Grass
end
