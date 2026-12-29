import H4LinesUnique
import H4EulerSpreadSame

/-! # 独立六直線の開集合から射影空間の積への補正類の延長 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

open H4.LM.Corrected H4.Stacks433.A3
variable (A : Tuple 6)

abbrev onD := corrected (B.canonical (baseD A))

/-- 同じ源に由来する定数項と二つの補正項を同時に延長する。 -/
theorem extend_corrected (S : Source (baseD A)) :
    ∃ (T : Source A.p) (u : S.Y ⟶ T.Y),
      IsPullback u S.f T.f (j A) ∧ codim T = codim S ∧
      Work.T06.lift (openChow (j A) 8) ((classes A).gen T) = (onD A).gen S := by
  obtain ⟨T,u,hu,hd⟩ := extend A S
  exact ⟨T,u,hu,hd,Spread.generator (Spread.same ℚ) (Spread.same_dim ℚ)
    (over_rat _ _) (Cotangent.models A.p) (Cotangent.models (baseD A)) S T hu⟩

theorem corrected_lift {d : ℤ} {x : Carrier (D A)} (hx : x ∈ (onD A).M d) :
    ∃ y ∈ (classes A).M d, Work.T06.lift (openChow (j A) 8) y = x :=
  Spread.same_group (s:=A.p) (t:=baseD A) A.qp (j A) rfl hx

/-- 制限が x となる補正類が積の上にただ一つある。 -/
theorem unique_lift {x : Carrier (D A)} (hx : x ∈ (onD A).M 2) :
    ∃! y : Carrier A.Y, y ∈ (classes A).M 2 ∧
      Work.T06.lift (openChow (j A) 8) y = x := by
  obtain ⟨y,hy,e⟩ := corrected_lift A hx
  obtain ⟨h₀,h₁,h₂⟩ := degrees A hy
  exact ⟨y,⟨hy,e⟩,fun _ hz => identify A hz.1 h₀ h₁ h₂ (hz.2.trans e.symm)⟩

/-- H4 に使う六つの射影空間の積。 -/
theorem six_lift {x : Carrier (D six)} (hx : x ∈ (onD six).M 2) :
    ∃! y : Carrier six.Y, y ∈ (classes six).M 2 ∧
      Work.T06.lift (openChow (j six) 8) y = x :=
  unique_lift six hx

#check extend_corrected
#check corrected_lift
#check six_lift
#print axioms extend_corrected
#print axioms six_lift
end H4.Stacks433.EulerGeometry.Lines
end
