import H4LinesTransfer
import H4EulerSpreadRestrict

/-! # 補正群 M² での六直線の積と独立開部分の比較 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable (A : Tuple 6)

def corrected_restriction : (classes A).M 2 →+ (onD A).M 2 where
  toFun x := ⟨_,Spread.restrict_group (p:=A.p) (q:=baseD A) (j A) rfl x.property⟩
  map_zero' := Subtype.ext (map_zero (Work.T06.lift (openChow (j A) 8)))
  map_add' x y := Subtype.ext (map_add (Work.T06.lift (openChow (j A) 8)) x.val y.val)

def corrected_comparison : (classes A).M 2 ≃+ (onD A).M 2 :=
  AddEquiv.ofBijective (corrected_restriction A) (by
    constructor
    · intro x y e
      obtain ⟨a,b,c⟩ := degrees A y.property
      exact Subtype.ext (identify A x.property a b c (congrArg Subtype.val e))
    · intro x
      obtain ⟨y,hy,e⟩ := corrected_lift A x.property
      exact ⟨⟨y,hy⟩,Subtype.ext e⟩)

/-- 六直線での同型の逆写像は三成分の同時延長を返す。 -/
theorem extend_restrict (x : (onD six).M 2) :
    Work.T06.lift (openChow (j six) 8) ((corrected_comparison six).symm x).val = x.val :=
  congrArg Subtype.val ((corrected_comparison six).apply_symm_apply x)

#check corrected_comparison six
#check extend_restrict
#print axioms corrected_comparison
#print axioms extend_restrict
end H4.Stacks433.EulerGeometry.Lines
end
