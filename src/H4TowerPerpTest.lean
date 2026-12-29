import H4TowerPerpNormal

/-! # 切断の零条件を全試験スキームで比較する

局所化した六座標の少なくとも一つが単元になることは
各ファイバーに切断が消えない点が一つあれば従う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.Work.T06
open H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Perp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open H4.Stacks433.Homogeneous H4.Stacks433.EulerGeometry.Polar H4.Stacks433
variable {X Y T D Z : Scheme.{0}} {n : ℕ}
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Stacks433.Two.Six.Local
variable {K : Type} [Field K] (z : Plane K) (e : Gr.Index)

def evalLine (π : Y ⟶ X) (a : Y ⟶ z.atInfinity) (v : Family X 14) : Values Y :=
  Polar.form (Homogeneous.read π v) (Head.rest (Homogeneous.read a (packet z)))

def Active (π : Y ⟶ X) (s : Values Y) : Prop :=
  ∀ x : X, ∃ y : Y, π y = x ∧ IsUnit (s y)

theorem active_pull {π : Y ⟶ X} {s : Values Y} (h : Active π s) (u : T ⟶ X) :
    Active (pullback.snd π u) (EulerGeometry.read (pullback.fst π u) s) := by
  intro t
  obtain ⟨y,hy,hs⟩ := h (u t)
  obtain ⟨z,hz,ht⟩ := Scheme.Pullback.exists_preimage_pullback y t hy
  refine ⟨z,ht,?_⟩
  exact (show IsUnit (s (pullback.fst π u z)) by rw [hz];exact hs).map _

theorem spans_of_active {π : Y ⟶ X} {x : Family X n} {y : Family Y n}
    (h : Active π (Polar.form (Homogeneous.read π x) y)) : Spans x := by
  intro t
  obtain ⟨b,rfl,hb⟩ := h t
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum hb
  exact ⟨i,IsUnit.of_map (π.stalkMap b).hom _ (isUnit_of_mul_isUnit_left hi)⟩

theorem form_unit {x y y' : Family X n} (h : Homogeneous.Same y y') (t : X) :
    IsUnit (Polar.form x y t) ↔ IsUnit (Polar.form x y' t) := by
  obtain ⟨u,hu⟩ := h t
  have he : Polar.form x y t = (u : _) * Polar.form x y' t := by
    simp only [Polar.form,hu,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  exact ⟨isUnit_of_mul_isUnit_right,u.isUnit.mul⟩

theorem normal_test {a : Y ⟶ z.atInfinity} {π : Y ⟶ X}
    (w : X ⟶ Gr.chart) (v : Family X 14)
    (recov : Homogeneous.Same
      (Two.Six.Local.extend e (π ≫ w) (pick e (Homogeneous.read a (packet z))))
      (Homogeneous.read a (packet z))) :
    (Active π (evalLine z π a v) → Spans (normal e w v)) ∧
    ∀ {T : Scheme.{0}} (g : T ⟶ Y),
      Polar.form (Homogeneous.read (g ≫ π) (normal e w v))
        (Homogeneous.read g (six e (Homogeneous.read a (packet z)))) = 0 ↔
      EulerGeometry.read g (evalLine z π a v) = 0 := by
  constructor
  · intro h
    apply spans_of_active (π:=π) (y:=six e (Homogeneous.read a (packet z)))
    rw [normal_read,form_normal]
    intro t
    obtain ⟨b,hb,hu⟩ := h t
    exact ⟨b,hb,(form_unit (Head.rest_same recov) b).mpr hu⟩
  intro T g
  rw [Homogeneous.read_comp,← form_base,normal_read,form_normal,evalLine,form_base,form_base]
  have h := (Head.rest_same recov).base g
  exact ⟨form_zero _ h.symm,form_zero _ h⟩

#print axioms active_pull
#print axioms spans_of_active
#print axioms normal_test
end H4.Stacks433.Perp
end
