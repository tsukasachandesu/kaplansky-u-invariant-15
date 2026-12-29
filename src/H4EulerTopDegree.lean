import H4EulerTopAction
import H4EulerTopData
import H4EulerGroundBound

/-!
# 分裂模型上の積分値

点の切断から基準値を得て、九つの関係を実際の商束作用で満たす。
表の値や交点数を仮定に置かない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.TopNumbers
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

attribute [local instance] noethStage stageIntegral rootsChar
open PointCut H4.Stacks433.Two.Ground.Split
variable {F : Type} [Field F] (f : K₀ →+* F)

def integral (m : Expo) : ℤ :=
  degreeOn f (monomial (op f) m (prime 0 (genericPoint (model f))))

theorem commute (i j : ℕ) : Commute (op f i) (op f j) := by
  have e := quotientAt_commute f 0 i j
  rw [quotientAt_integral] at e
  exact e

theorem of_point (h : degreeOn f (six f (prime 0 (genericPoint (model f)))) = 64) :
    Laws (integral f) := by
  let L : AddMonoid.End (CH (model f) 0) →+ ℤ :=
    (degreeOn f).comp (AddMonoidHom.eval (prime 0 (genericPoint (model f))))
  apply action_laws (op f) (commute f) _ (fun _ => quotient_stop f) _ _ L
  · simpa only [monomial,point,six,pow_zero,pow_one,mul_one] using
      (show L (six f) = 64 from h)
  · unfold op
    rw [← quotientAt_integral,quotientAt_unit]
  · unfold op
    rw [← quotientAt_integral]
    exact fun _ => rank_three f 0
  · unfold op
    rw [← quotientAt_integral]
    exact reciprocal_rank f 0

theorem closed_laws [IsAlgClosed F] : Laws (integral f) :=
  of_point f (closed_degree f)

theorem split_laws : Laws (integral ((Family.inclusion f).comp f)) :=
  of_point _ (split_degree f)

theorem closed_value [IsAlgClosed F] (m : Expo) (hm : 0 < numbers.order m) :
    integral f m = numbers.value m :=
  Table.read numbers_valid (closed_laws f) m hm

theorem split_value (m : Expo) (hm : 0 < numbers.order m) :
    integral ((Family.inclusion f).comp f) m = numbers.value m :=
  Table.read numbers_valid (split_laws f) m hm

#print axioms closed_value
#print axioms split_value

end H4.Stacks433.Two.Ground.TopNumbers
end
