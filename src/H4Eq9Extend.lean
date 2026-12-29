import H4Eq9Project

/-! # 式 (9)　直交射影済みの列に双対行を付ける -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.LM H4.LM.Bertini H4.Stacks433.Homogeneous
open H4.Stacks433.EulerGeometry H4.Stacks433.A3
namespace H4.Stacks433.Eq9.Rows
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {X Y : Scheme.{0}} {I : Type} [Fintype I] [DecidableEq I]
    (F : Rows X I) {L H : Line X} {u v : Vec X}
    (hu : ∀ j, L.IsSection (u j)) (hv : ∀ j, H.IsSection (v j))
    (per : ∀ i x, Polar.form (F.b i) u x = 0) (unit : ∀ x, IsUnit (Polar.form u v x))

def normalize {u v : Vec X} (unit : ∀ x, IsUnit (Polar.form u v x)) : Vec X :=
  fun j x => project F.b F.a v j x * ↑(unit x).unit⁻¹

include hu hv in
theorem regular (j : Fin 15) : (dual L).IsSection (F.normalize unit j) := by
  exact section_div (project_regular F.flip.col F.flip.row hv j) (Polar.regular hu hv) unit

theorem orthogonal (i : I) (x : X) : Polar.form (F.normalize unit) (F.a i) x = 0 := by
  rw [scalar]
  have e := F.flip.perp v i x
  change Polar.form (F.a i) (project F.b F.a v) x = 0 at e
  simp only [Polar.form,normalize,← mul_assoc,← Finset.sum_mul]
  rw [show ∑ j, F.a i j x * project F.b F.a v j x = 0 from e,zero_mul]

include per in
theorem one (x : X) : Polar.form (F.normalize unit) u x = 1 := by
  rw [scalar]
  have e : Polar.form u (project F.b F.a v) x = Polar.form u v x := by
    rw [form_project]
    have hz (i : I) : Polar.form u (F.b i) x = 0 := (scalar x _ _).trans (per _ _)
    simp [hz]
  simp only [Polar.form,normalize,← mul_assoc,← Finset.sum_mul]
  rw [show ∑ j, u j x * project F.b F.a v j x = Polar.form u v x from e]
  exact (unit x).unit.mul_inv

def extend (hu : ∀ j, L.IsSection (u j)) (hv : ∀ j, H.IsSection (v j))
    (per : ∀ i x, Polar.form (F.b i) u x = 0) (unit : ∀ x, IsUnit (Polar.form u v x)) :
    Rows X (Option I) where
  L := Option.rec L F.L
  a := Option.rec u F.a
  b := Option.rec (F.normalize unit) F.b
  col := by
    rintro (_ | i)
    · exact hu
    · exact F.col i
  row := by
    rintro (_ | i)
    · exact F.regular hu hv unit
    · exact F.row i
  pair := by
    rintro (_ | i) (_ | j) x
    · exact F.one per unit x
    · exact F.orthogonal unit j x
    · exact per i x
    · simpa using F.pair i j x

omit [Fintype I] in
include per in
theorem perp_pull (g : Y ⟶ X) (i : I) (x : Y) :
    Polar.form ((F.pull g).b i) (Homogeneous.read g u) x = 0 := by
  change Polar.form (Homogeneous.read g (F.b i)) _ x = _
  rw [← Polar.form_base]
  change (g.stalkMap x).hom (Polar.form (F.b i) u (g x)) = _
  rw [per,map_zero]

#print axioms regular
#print axioms orthogonal
#print axioms one
#print axioms extend
#print axioms perp_pull
end H4.Stacks433.Eq9.Rows
end
