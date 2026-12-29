import H4EulerOrderedExpansion

/-! # 六直線上の通常の Chow 類から三成分を読む -/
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
open H4.Work.T09.Seed (seedGroup)
open H4.Work.T09.GrNumbers H4.LM.Corrected

/-- 低次の項を測る二つの次数と、重み 5, 8 での線形結合。 -/
def survey (a b c : List ℕ → ZMod 8) : Triple :=
  row (4*a [2] - 2*a [1,1]) (a [1,1] - a [2])
    (2*b [1,1,1,1,1] + 6*b [1,1,1,2] + 2*b [1,1,3] + 2*b [1,2,2] +
      6*b [1,4] + 6*b [2,3] + 2*b [5])
    (2*c [1,1,1,1,1,3] + 4*c [1,1,1,1,4] + 6*c [1,1,1,5] + 4*c [1,1,2,4] +
      6*c [1,1,3,3] + 6*c [1,2,2,3] + 4*c [1,2,5] + 4*c [1,3,4] + 2*c [1,7] +
      4*c [2,2,2,2] + 4*c [2,2,4] + 4*c [2,3,3] + 4*c [4,4] + 4*c [8])

def profile : Carrier six.Y →+ Triple where
  toFun x := survey (fun l => coeff 6 l x.1) (fun l => coeff 6 l x.2.1)
    (fun l => coeff 6 l x.2.2)
  map_zero' := by simp [survey,row]
  map_add' := by
    intro x y
    simp [survey,row,mul_add,mul_sub]
    refine ⟨?_,?_,?_⟩ <;> abel

theorem Records.profile_eq {x : Carrier six.Y} (h : Records (n:=6) d x p u w) :
    profile x = result p u w := by
  have e (l) (hl : Valid 6 l) := (h l hl).2.1
  have f (l) (hl : Valid 6 l) := (h l hl).2.2.1
  have g (l) (hl : Valid 6 l) := (h l hl).2.2.2
  simp (disch := unfold Valid; decide) [profile,survey,e,f,g,result,
    H4.Work.T09.GrNumbers.B,Z,five,eight]

theorem six_profile {x : Carrier six.Y} (hx : x ∈ (moduleAt 6).M 2) :
    ∃ p u w : Coeff, Records (n:=6) 2 x p u w ∧
      (profile x ∈ seedGroup ↔ 2 ∣ sum5 (five u) ∧ 8 ∣ Z (eight w) + 4 * cross u) := by
  obtain ⟨p,u,w,h⟩ := six_expansion hx
  exact ⟨p,u,w,h,by rw [h.profile_eq,result_iff]⟩

#print axioms six_profile

end H4.Stacks433.EulerGeometry.Lines
end
