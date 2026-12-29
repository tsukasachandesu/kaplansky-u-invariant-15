import H4EulerOrderedProfile
import H4EulerOrderedPoint

/-! # 六直線での反例から三次元または六次元の滑らかな射影多様体を取り出す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM hiding Z
open H4.LM.Truncated
open H4.Work.T09.GrNumbers.Ordered
open scoped Classical
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Lines
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000
variable {n : ℕ} {d : ℤ} {p u w : Coeff}
open H4.Work.T09 (row)
open H4.Work.T09.GrNumbers H4.LM.Corrected
open H4.Work.T09.Seed (seedGroup)
set_option maxHeartbeats 1000000

theorem witness {x : Carrier six.Y} (hx : x ∈ (moduleAt 6).M 2)
    (bad : profile x ∉ seedGroup) : Fails₃ ∨ Fails₆ := by
  obtain ⟨p,u,w,h,eq⟩ := six_profile hx
  by_contra no
  have a (l) (hl : Valid 6 l) (s : l.sum = 5) : 2 ∣ u l := by
    have v := (h l hl).1
    rw [s,show (2:ℤ) - (↑(5:ℕ):ℤ) = -3 by decide] at v
    exact of_not_not fun e => no (.inl (v.detect₃ e))
  have b (l) (hl : Valid 6 l) (s : l.sum = 8) : 4 ∣ w l := by
    have v := (h l hl).1
    rw [s,show (2:ℤ) - (↑(8:ℕ):ℤ) = -6 by decide] at v
    exact of_not_not fun e => no (v.detect₆ e)
  apply bad
  rw [eq]
  have ha0 := a [1,1,1,1,1] (by unfold Valid; decide) (by decide)
  have ha1 := a [1,1,1,2] (by unfold Valid; decide) (by decide)
  have ha2 := a [1,1,3] (by unfold Valid; decide) (by decide)
  have ha3 := a [1,2,2] (by unfold Valid; decide) (by decide)
  have ha4 := a [1,4] (by unfold Valid; decide) (by decide)
  have ha5 := a [2,3] (by unfold Valid; decide) (by decide)
  have ha6 := a [5] (by unfold Valid; decide) (by decide)
  have ha7 := a [1,1,2,1] (by unfold Valid; decide) (by decide)
  have ha8 := a [1,3,1] (by unfold Valid; decide) (by decide)
  have ha9 := a [2,2,1] (by unfold Valid; decide) (by decide)
  have ha10 := a [4,1] (by unfold Valid; decide) (by decide)
  have hb0 := b [1,1,1,1,1,3] (by unfold Valid; decide) (by decide)
  have hb1 := b [1,1,1,1,4] (by unfold Valid; decide) (by decide)
  have hb2 := b [1,1,1,5] (by unfold Valid; decide) (by decide)
  have hb3 := b [1,1,2,4] (by unfold Valid; decide) (by decide)
  have hb4 := b [1,1,3,3] (by unfold Valid; decide) (by decide)
  have hb5 := b [1,2,2,3] (by unfold Valid; decide) (by decide)
  have hb6 := b [1,2,5] (by unfold Valid; decide) (by decide)
  have hb7 := b [1,3,4] (by unfold Valid; decide) (by decide)
  have hb8 := b [1,7] (by unfold Valid; decide) (by decide)
  have hb9 := b [2,2,2,2] (by unfold Valid; decide) (by decide)
  have hb10 := b [2,2,4] (by unfold Valid; decide) (by decide)
  have hb11 := b [2,3,3] (by unfold Valid; decide) (by decide)
  have hb12 := b [4,4] (by unfold Valid; decide) (by decide)
  have hb13 := b [8] (by unfold Valid; decide) (by decide)
  simp [sum5,five,Z,eight,cross]
  omega

#print axioms witness

end H4.Stacks433.EulerGeometry.Lines
end
