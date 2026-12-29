import H4Work05FiberLevels
import H4Work05Homogeneous

/-! # 一般ファイバー内部の零切断と Euler 公式から生成を導く

作用の指定余次元成分を取っても Euler 公式は保たれる。
通常の Gr の Chern 作用と体拡大の比較を経由しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

local instance noethP : AlgebraicGeometry.IsNoetherian P := noeth fieldMap
theorem uniform : UniformCovers P :=
  uniform_of_dimension_formula (graded_of_finiteType fieldMap)
def chern (u : Op P) := Weight.shift uniform u

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6) (u : Op P)

def LeftInverse (z : StageOver a) (hi : i.val < 6) : Prop :=
  ∃ back : CH (totalSpace i z) 0 →+ CH z.Y 0,
    ∀ y, back ((rankTotal z hi).pull (prime 0 y)) = prime 0 y

def Top (z : StageOver a) (hi : i.val < 6) (u : Op P) : Prop :=
  ∀ x : P, closedPush (b i z) 0 ((rankSub z).pull (z.ρ (prime 0 x))) =
    (rankTotal z hi).pull (z.ρ (u (codim i) (prime 0 x)))

theorem index_le (hi : i.val < 6) : codim i ≤ 6 := by
  rw [Diagonal.codim,if_pos hi]
  omega

theorem index_eq (hi : i.val < 6) (u : Op P) : rankSix u (codim i) = u (codim i) := by
  rw [rankSix,if_neg (codim_pos i).ne',if_pos (index_le hi)]

/-- 入力の斉次性は使わず、閉埋め込みによる余次元の増加から導く。 -/
theorem top_component (top : Top z hi u)
    (prev : Frame.Tower (rankSix (chern u)) (rankSix (chern u)) z.ρ) :
    Top z hi (rankSix (chern u)) := by
  let s := z.down ≫ fieldMap
  have he := rankTotal z hi
  have hb := rankSub z
  have := he.integral
  have := hb.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (q i z)
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (w i z)
  have ge := graded_of_finiteType (q i z ≫ s)
  have gb := graded_of_finiteType (w i z ≫ s)
  let F := he.pull.comp z.ρ
  have gr {n x} (hx : x ∈ degree P 0 n) : F x ∈ degree (totalSpace i z) 0 n :=
    pull_graded (q i z) (conditions_of_geometricallyReduced _) ge (prev.graded hx)
  intro x
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_height P x)
  have hx : prime 0 x ∈ degree P 0 d := ⟨_,single_hom hd.symm,rfl⟩
  have hv : hb.pull (z.ρ (prime 0 x)) ∈ degree (sub i z) 0 d :=
    pull_graded (w i z) (conditions_of_geometricallyReduced _) gb (prev.graded hx)
  have hm : F (u (codim i) (prime 0 x)) ∈ degree (totalSpace i z) 0 (d + codim i) := by
    rw [show F (u (codim i) (prime 0 x)) = _ from (top x).symm]
    exact closedPush_degree (f:=b i z) (he.shift s hb (b i z)) hv
  rw [index_eq hi,chern,Weight.shift_apply _ _ _ hx,top x]
  exact ((Weight.project_map uniform (uniform_of_dimension_formula ge) F gr _ _).trans
    (projectCH_fix _ hm)).symm

def cutOver (zero : LeftInverse z hi) (top : Top z hi u)
    (prev : Frame.Tower (rankSix (chern u)) (rankSix (chern u)) z.ρ) :
    Cut z.ρ (nextSpace i z) (codim i) (rankSix (chern u) (codim i)) :=
  bundleCut (z.down ≫ fieldMap) (rankTotal z hi) (rankSub z) (b i z) (j i z) (outside z)
    zero.choose zero.choose_spec
    (by rw [index_eq hi]; exact Weight.shift_mem uniform u (codim i))
    (top_component z hi u top prev)

/-- 実際の六段に限った二つの公式。 -/
def Laws (u : Op P) : Prop :=
  ∀ (i : I) (hi : i.val < 6),
    LeftInverse (i:=i) (stage i.val hi.le) hi ∧ Top (i:=i) (stage i.val hi.le) hi u

variable {u}
theorem tower (h : Laws u) (n : ℕ) (hn : n ≤ 6) :
    Frame.Tower (rankSix (chern u)) (rankSix (chern u)) (stage n hn).ρ := by
  induction n with
  | zero =>
    let idPull : Pull P P := {
      hom := AddMonoidHom.id _
      inj := fun _ _ e => e
      graded := fun x => x
      onto := fun {d y} hy => ⟨y,hy,rfl⟩ }
    exact Frame.Tower.start idPull
  | succ n ih =>
    let k : I := ⟨n,by omega⟩
    obtain ⟨zero,top⟩ := h k hn
    have prev := ih (by omega)
    exact Frame.Tower.step prev (codim_pos k) (.inl rfl)
      (cutOver (i:=k) _ hn u zero top prev)

theorem generated (h : Laws u) (d : ℕ) : degree P 0 d ≤ words (quotientChern (chern u)) d := by
  have t := tower h 6 le_rfl
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · subst d; exact zero_degree _
    intro x hx
    refine t.kernel _ ?_ hx ?_
    · rintro k hk n rfl y hy
      have v := subbundle_mem (ih n (by omega) hy) k
      exact ⟨v,v⟩
    · have a := t.graded hx
      rw [terminal_vanishing d (by omega)] at a
      exact a

theorem initial_span (h : Laws u) :
    H4.LM.Truncated.Operators.InitialSpan (quotientChern (chern u)) := by
  have span (d : ℕ) : chow P d ≤ (words (quotientChern (chern u)) d).map (reduce 8) := by
    rw [Low.chow_eq fieldMap]
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨cl 0 v,generated h d ⟨v,hv,rfl⟩,rfl⟩
  exact ⟨span 2,span 5,span 8⟩

#print axioms top_component
#print axioms initial_span
end H4.Work.T05.OnFiber
end
