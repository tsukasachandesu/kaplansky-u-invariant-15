import H4Work05Moments
import H4SeedGrEuler
import H4SeedGrClosure

/-!
# 射影束上の七つの順像から、六段の二公式を同時に得る

無限遠の旗、全体の次数と既選の i 列の張る射影 i 空間の次数を使う。
最高 Chern 作用は初段での順像の逆級数として定める。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 790000

open H4.LM H4.Work.T05.Infinity
open Compactification (closure affine projective)

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

/-- 計算は整数係数。plane では各素サイクルについて一つの射影閉包を選べばよい。 -/
structure Data (z : StageOver a) (hi : i.val < 6) where
  L : CH z.Y 0 →+ CH (closure z) 0
  H : AddMonoid.End (CH (closure z) 0)
  push : CH (closure z) 0 →+ CH z.Y 0
  flags : Flags (Compactification.boundary z) (Compactification.projection z) L H
  norm : Normalized L H push
  full : ∀ y : z.Y, openChow (affine z) 0 (L (prime 0 y)) = (rankTotal z hi).pull (prime 0 y)
  plane : ∀ x : P, ∃ v : CH (closure z) 0,
    openChow (affine z) 0 v = closedPush (b i z) 0 ((rankSub z).pull (z.ρ (prime 0 x))) ∧
    ∀ j, j ≤ 6 → push ((H ^ j) v) = if j = i.val then z.ρ (prime 0 x) else 0


variable {z hi}
abbrev Data.S (d : Data z hi) := Infinity.series d.L d.H d.push

/-- L の全空間への制限の左逆を、射影閉包上の値から作る。 -/
theorem Data.back (d : Data z hi) :
    ∃ r : CH (totalSpace i z) 0 →+ CH z.Y 0,
      (∀ y, r ((rankTotal z hi).pull (prime 0 y)) = prime 0 y) ∧
      ∀ v, r (openChow (affine z) 0 v) = evaluate d.L d.H d.push v := by
  obtain ⟨r,e⟩ := descends (affine z) (Compactification.boundary z) (Compactification.projection z)
    d.L d.H d.push (fun x => (Compactification.outside_iff z x).mp) d.norm d.flags
  refine ⟨r,fun y => ?_,e⟩
  rw [← d.full,e]
  simpa only [pow_zero,AddMonoid.End.one_apply,if_true] using
    evaluate_power d.L d.H d.push d.norm 0 (by decide) (prime 0 y)

theorem Data.zero (d : Data z hi) : LeftInverse z hi := by
  obtain ⟨r,inv,_⟩ := d.back
  exact ⟨r,inv⟩

theorem Data.kills (d : Data z hi) : Kills (atZero z hi) :=
  (zero_descends_iff z hi).mpr d.zero

/-- 既選の列の射影閉包の次数から、各段での Chern 作用を取り出す。 -/
theorem Data.euler (d : Data z hi) (x : P) :
    closedPush (b i z) 0 ((rankSub z).pull (z.ρ (prime 0 x))) =
      (rankTotal z hi).pull (Moments.chern d.S (codim i) (z.ρ (prime 0 x))) := by
  obtain ⟨r,inv,e⟩ := d.back
  have h : r.comp (rankTotal z hi).pull = AddMonoidHom.id _ := ext_prime inv
  have right (y : CH (totalSpace i z) 0) : (rankTotal z hi).pull (r y) = y := by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective y
    have hr : r (cl 0 c) = linear (atZero z hi) c :=
      (congrArg r (atZero_cycles z hi c).symm).trans (DFunLike.congr_fun h _)
    exact (congrArg (rankTotal z hi).pull hr).trans (atZero_cycles z hi c)
  obtain ⟨v,hv,hdeg⟩ := d.plane x
  have eq : r (openChow (affine z) 0 v) = Moments.chern d.S (codim i) (z.ρ (prime 0 x)) := by
    rw [e,Diagonal.codim,if_pos hi]
    exact evaluate_plane d.L d.H d.push v i.val hi.le _ hdeg
  rw [← hv,← eq,right]

/-- 逆級数のうち 1 から 6 次の成分だけで基底変換を比較する。 -/
def truncate {X : Scheme.{0}} (s : Op X) : Op X :=
  fun k => if 1 ≤ k ∧ k ≤ 6 then s k else 0

theorem chern_truncate {X : Scheme.{0}} (s : Op X) :
    Moments.chern (truncate s) = Moments.chern s := by
  have eq : Todd.totalSix (R:=AddMonoid.End (CH X 0)) (truncate s) =
      Todd.totalSix (R:=AddMonoid.End (CH X 0)) s := by
    ext n
    simp only [Todd.totalSix,PowerSeries.coeff_mk,truncate]
    split_ifs <;> first | rfl | omega
  unfold Moments.chern Todd.virtual Todd.virtualSeries
  rw [eq]

def Compatible (d : Data z hi) (s : Op P) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 6 → ∀ x : P, z.ρ (s k (prime 0 x)) = d.S k (z.ρ (prime 0 x))

theorem Data.top (d : Data z hi) {s : Op P} (compat : Compatible d s) :
    Top z hi (Moments.chern s) := by
  have hc (k : ℕ) (x : CH P 0) : z.ρ (truncate s k x) = truncate d.S k (z.ρ x) := by
    by_cases h : 1 ≤ k ∧ k ≤ 6
    · have e : z.ρ.comp (s k) = (d.S k).comp z.ρ := ext_prime (compat k h.1 h.2)
      simp only [truncate,if_pos h]
      exact DFunLike.congr_fun e x
    · simp [truncate,h]
  intro x
  have e := Moments.chern_natural z.ρ _ _ hc (codim i) (prime 0 x)
  rw [chern_truncate,chern_truncate] at e
  rw [e]
  exact d.euler x

abbrev Family := ∀ (i : I) (hi : i.val < 6), Data (i:=i) (stage i.val hi.le) hi

/-- 最初の段の射影束で作用が決まる。 -/
def base (D : Family) : Op P := (D 0 (by decide)).S
def Comparison (D : Family) : Prop :=
  ∀ (i : I) (hi : i.val < 6), 0 < i.val → Compatible (D i hi) (base D)

theorem laws (D : Family) (h : Comparison D) : Laws (Moments.chern (base D)) := by
  intro i hi
  refine ⟨(D i hi).zero,(D i hi).top ?_⟩
  by_cases he : i = 0
  · subst i; intro k _ _ x; rfl
  exact h i hi (Nat.pos_of_ne_zero fun e => he (Fin.ext e))

theorem span (D : Family) (h : Comparison D) :
    H4.LM.Truncated.Operators.InitialSpan (quotientChern (OnFiber.chern (Moments.chern (base D)))) :=
  OnFiber.initial_span (laws D h)

#print axioms Data.kills
#print axioms Data.euler
#print axioms span
end H4.Work.T05.OnFiber.Projective
end
