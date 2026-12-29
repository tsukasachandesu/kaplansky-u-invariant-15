import H4EulerOrderedWitness
import H4EulerOrderedMonomial

/-! # 六直線で検出する障害の必要十分条件

点の一つの源から、次数 5 または 8 の単項式を掛けて反例を戻す。
通常の Grassmann 多様体から来ることはここでは要求しない。
-/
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

theorem variety_values (W : Variety) :
    ∃ a b c, PointValue (-↑W.dim) a b c ∧ number₃ W = ↑b ∧ number₆ W = ↑c := by
  let val (z : CH (spaces 0).Y 8) : ℤ := (coeff 0 [] z).val
  have e (z : CH (spaces 0).Y 8) : coeff 0 [] z = (↑(val z) : ZMod 8) := by simp [val]
  let x := (moduleAt 0).gen W
  exact ⟨val x.1,val x.2.1,val x.2.2,⟨x,point_gen W,e _,e _,e _⟩,e _,e _⟩

theorem fails_iff :
    (∃ x ∈ (moduleAt 6).M 2, profile x ∉ seedGroup) ↔ Fails₃ ∨ Fails₆ := by
  constructor
  · rintro ⟨x,hx,bad⟩
    exact witness hx bad
  rintro (⟨W,hW,e⟩ | ⟨W,hW,e⟩)
  · obtain ⟨a,b,c,v,r,_⟩ := variety_values W
    rw [hW] at v
    obtain ⟨y,hy,h⟩ := monomial v [5,0,0,0,0,0]
    refine ⟨y,hy,?_⟩
    rw [h.profile_eq,result_iff]
    intro g
    have hb := g.1
    simp [sum5,five,place,List.headD] at hb
    rw [r,show (4:ZMod 8) = ↑(4:ℤ) by decide,← Int.cast_mul,
      Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] at e
    omega
  · obtain ⟨a,b,c,v,_,r⟩ := variety_values W
    rw [hW] at v
    obtain ⟨y,hy,h⟩ := monomial v [1,7,0,0,0,0]
    refine ⟨y,hy,?_⟩
    rw [h.profile_eq,result_iff]
    intro g
    have hc := g.2
    simp [Z,eight,cross,place,List.headD] at hc
    rw [r,show (2:ZMod 8) = ↑(2:ℤ) by decide,← Int.cast_mul,
      Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] at e
    omega

#print axioms fails_iff


/-- 六直線の積全体では、点の二つの整除性は丁度必要十分である。 -/
theorem profile_iff :
    (∀ x ∈ (moduleAt 6).M 2, profile x ∈ seedGroup) ↔
      (∀ W : Variety, W.dim = 3 → 4 * number₃ W = 0) ∧
      (∀ W : Variety, W.dim = 6 → 2 * number₆ W = 0) := by
  simpa [Fails₃,Fails₆,not_or] using not_congr fails_iff

#print axioms profile_iff

end H4.Stacks433.EulerGeometry.Lines
end
