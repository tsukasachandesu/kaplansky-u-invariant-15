import H4SeedGrFlagPoints
import H4Work05Degree

/-!
# 座標旗に沿う一回の切断から平面の全次数を計算する

無限遠との交叉は原点切断の上で自動的に消える。
既選列の自明平面には座標旗を使い、非自明な全束には適用しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.LM
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 770000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

namespace Faces
open Topology

theorem center_inside {x : z.Y} {y : closure z} (e : y ≤ center z x) :
    y ∈ Set.range (affine z) := by
  obtain ⟨u,rfl⟩ := H4.LM.closed_lower (center z) e
  exact ⟨b i z (origin z u),rfl⟩

theorem center_disjoint (x : z.Y) (y : infinity z) :
    ¬ boundary z y ≤ center z x :=
  fun h => (outside_iff z _).mpr ⟨y,rfl⟩ (center_inside z h)

theorem lower_dropped (x : z.Y) {d : ℕ} (hd : d ≤ i.val) (pos : 0 < d) :
    prime 0 (point z x d) ∈ Projective.dropped z := by
  refine AddSubgroup.subset_closure ⟨point z x d,?_,rfl⟩
  rw [above]
  intro e
  have eq := dim z x d hd
  rw [← e] at eq
  omega

variable (H : AddMonoid.End (CH (closure z) 0))

/-- 無限遠の切断の台が元の素サイクルに含まれるなら、原点に寄与しない。 -/
theorem cap_center
    (supp : ∀ y : closure z, y ∈ Set.range (affine z) →
      ∃ c : H4.Generic.Cycles.Cycle (infinity z),
        (∀ v, c v ≠ 0 → boundary z v ≤ y) ∧ H (prime 0 y) = closedPush (boundary z) 0 (cl 0 c))
    (x : z.Y) : H (prime 0 (center z x)) = 0 := by
  obtain ⟨c,hc,eq⟩ := supp _ (center_inside z (x:=x) le_rfl)
  have e : c = 0 := by
    ext v
    exact not_not.mp (fun h => center_disjoint z x v (hc v h))
  rw [eq,e,map_zero,map_zero]

/-- 旗の隣接する二項の交叉だけでべきと余った切断の寄与を決定する。 -/
theorem plane_power (x : z.Y)
    (step : ∀ d, d < i.val → H (prime 0 (point z x (d+1))) = prime 0 (point z x d))
    (last : H (prime 0 (center z x)) = 0) (j : ℕ) :
    (H ^ j) (prime 0 (plane z x)) =
      if j ≤ i.val then prime 0 (point z x (i.val-j)) else 0 := by
  induction j with
  | zero => rw [pow_zero,if_pos (Nat.zero_le _),Nat.sub_zero,top]; rfl
  | succ j ih =>
    rw [pow_succ']
    change H ((H ^ j) (prime 0 (plane z x))) = _
    rw [ih]
    rcases lt_trichotomy j i.val with h|h|h
    · rw [if_pos h.le,if_pos (show j+1 ≤ i.val from h),show i.val - j = (i.val - (j+1))+1 by omega,step _ (by omega)]
    · subst j
      rw [if_pos le_rfl,if_neg (by omega),Nat.sub_self,bottom,last]
    · rw [if_neg (not_le.mpr h),if_neg (by omega),map_zero]

theorem plane_cuts (x : z.Y)
    (step : ∀ d, d < i.val → H (prime 0 (point z x (d+1))) = prime 0 (point z x d))
    (last : H (prime 0 (center z x)) = 0) :
    Projective.Cuts z H x (plane z x) i.val := by
  intro j _ _
  rw [plane_power z H x step last]
  by_cases e : j = i.val
  · subst j
    rw [if_pos rfl,if_pos le_rfl,Nat.sub_self]
    exact ⟨_,above z x 0,by rw [bottom]; exact center_degree z x,
      by rw [sub_self]; exact AddSubgroup.zero_mem _⟩
  · rw [if_neg e]
    split
    · exact lower_dropped z x (by omega) (by omega)
    · exact AddSubgroup.zero_mem _

#print axioms cap_center
#print axioms plane_cuts
end Faces
end H4.Work.T05.OnFiber.Compactification
end
