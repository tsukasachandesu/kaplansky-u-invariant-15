import H4EulerIndexTest
import H4EulerTopCoordinates

/-!
# 塔の各体での有理像の偶性

命題 9 の塔では、余次元 2、5 のうち c₁² と c₁⁵ 以外の 6 行は
任意の Chow 類で偶数になる。余次元 8 の一部にも同じ判定を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
namespace H4.Stacks433.Two.Ground.Rational
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
attribute [local instance] noethStage stageIntegral rootsChar
variable {F K : Type} [Field F] [Field K]

open PointCut H4.Work.T09 Direct TopNumbers H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.Eighth.ComplexModel H4.Initial Kaplansky
variable {f : K₀ →+* F}

def evenRows : List (Fin 20) := [0,2,3,4,5,6,10,11,13,14,16,18]
def fourRows : List (Fin 20) := [4,11,13,14,18]

set_option maxRecDepth 3000 in
theorem guaranteed_rows :
    (∀ i ∈ evenRows, allows 6 2 i) ∧ (∀ i ∈ fourRows, allows 6 4 i) :=
  by decide +kernel

def reading (f : K₀ →+* F) (i : Fin 20) : CH (model f) 8 →+ ZMod 8 :=
  (Direct.read (splitTests f) i).comp (restriction f 8)

theorem tower_even (hist : Reached F f) {i : Fin 20}
    (hi : i ∈ evenRows) (x : CH (model f) 8) : (reading f i x).val % 2 = 0 := by
  have := charZero_stage f
  obtain ⟨z,hz⟩ := row_mod f ((index_tower hist).bound (coeff_ne f)) le_rfl
    (guaranteed_rows.1 i hi) x
  rw [reading,AddMonoidHom.comp_apply,hz]
  exact (show ∀ z : ZMod 8, ((2:ℤ) • z).val % 2 = 0 by decide) _

theorem tower_four (hist : Reached F f) {i : Fin 20}
    (hi : i ∈ fourRows) (x : CH (model f) 8) : (reading f i x).val % 4 = 0 := by
  have := charZero_stage f
  obtain ⟨z,hz⟩ := row_mod f ((index_tower hist).bound (coeff_ne f)) le_rfl
    (guaranteed_rows.2 i hi) x
  rw [reading,AddMonoidHom.comp_apply,hz]
  exact (show ∀ z : ZMod 8, ((4:ℤ) • z).val % 4 = 0 by decide) _

theorem tower_probe (hist : Reached F f) (x : Carrier (model f)) :
    (finiteProbe f x).1.val % 2 = 0 ∧ (finiteProbe f x).2.1.val % 2 = 0 := by
  change (reading f 0 x.1).val % 2 = 0 ∧ (reading f 2 x.2.1 - 2 * reading f 0 x.1).val % 2 = 0
  exact ⟨tower_even hist (by decide) _,(show ∀ a b : ZMod 8,
    b.val % 2 = 0 → (b - 2 * a).val % 2 = 0 by decide) _ _ (tower_even hist (by decide) _)⟩

theorem tower_tail (hist : Reached F f) (x : Carrier (model f)) :
    (decode (finiteProbe f (timesV _ x))).b % 2 = 0 := by
  change (decode (Direct.probe (splitTests f) (restrictAll (restriction f 8) (timesV _ x)))).b % 2 = 0
  rw [restrict_v,Direct.probe_v]
  change (decode (0,-2 * reading f 2 x.1,2 * (reading f 2 x.1 - reading f 8 x.2.1))).b % 2 = 0
  exact (show ∀ a b : ZMod 8, a.val % 2 = 0 →
    (decode (0,-2 * a,2 * (a-b))).b % 2 = 0 by decide) _ _ (tower_even hist (by decide) _)

#print axioms guaranteed_rows
#print axioms tower_even
#print axioms tower_four
#print axioms tower_probe
#print axioms tower_tail

end H4.Stacks433.Two.Ground.Rational
end
