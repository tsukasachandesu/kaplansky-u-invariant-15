import H4EulerHyperplane
import H4EulerSpreadIdeal
import H4EulerCenter

/-! # 生成された直線束の複数の切断を任意の試験スキームで表現する
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.LM.Bertini
local infixr:80 " ≫ₛₚ " => CategoryStruct.comp
variable {n : ℕ} (p : X ⟶ Spec (.of k)) {L : Line X}
    {u : Family X n} (hu : ∀ j, L.IsSection (u j)) (gu : Spans u)

include p hu gu in
/-- Classify the augmented coordinates and pull back the first coordinate
hyperplane, keeping the test on arbitrary, possibly nonreduced, schemes. -/
theorem one_cut {s : Values X} (hs : L.IsSection s) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X), IsClosedImmersion g ∧
      ∀ ⦃T : Scheme.{0}⦄ (r : T ⟶ X),
        (∃ h : T ⟶ Y, h ≫ₛₚ g = r) ↔ EulerGeometry.read r s = 0 := by
  let v : Family X (n+1) := Fin.cons s u
  have sec : ∀ j, L.IsSection (v j) := by
    intro j
    cases j using Fin.cases with
    | zero => exact hs
    | succ j => simpa [v] using hu j
  have gen : Spans v := by
    intro t
    obtain ⟨j,hj⟩ := gu t
    exact ⟨j.succ,by simpa [v] using hj⟩
  obtain ⟨a,⟨ha,h⟩,-⟩ := classify p sec gen
  let b := Head.embed k n
  refine ⟨_,pullback.fst a b,inferInstance,?_⟩
  intro T r
  have e := h.base r
  rw [std_read] at e
  change _ ↔ Homogeneous.read r v 0 = 0
  constructor
  · rintro ⟨j,rfl⟩
    apply Head.zero_same e
    rw [Category.assoc,pullback.condition,← Category.assoc]
    exact Head.first_zero k n _
  intro z
  obtain ⟨c,hc⟩ := Head.factor k n (Head.zero_same e.symm z)
  exact ⟨pullback.lift r c hc.symm,pullback.lift_fst ..⟩

include p hu gu in
/-- A finite list of sections of the same generated line bundle has a
scheme-theoretic common zero locus, stable under arbitrary pullback. -/
theorem all_cuts {r : ℕ} {s : Fin r → Values X} (hs : ∀ j, L.IsSection (s j)) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X), IsClosedImmersion g ∧ Spread.IsZeroScheme g s := by
  induction r generalizing X with
  | zero =>
    refine ⟨_,𝟙 X,inferInstance,?_⟩
    intro T r
    exact ⟨fun _ j => Fin.elim0 j,fun _ => ⟨r,Category.comp_id _⟩⟩
  | succ r ih =>
    obtain ⟨Y,g,hg,zg⟩ := one_cut p hu gu (hs 0)
    let s' := fun j : Fin r => EulerGeometry.read g (s j.succ)
    obtain ⟨Z,h,hh,zh⟩ := ih (g ≫ₛₚ p) (u:=Homogeneous.read g u)
      (fun j => section_read (hu j) g) (gu.base g) (s:=s') (fun j => section_read (hs j.succ) g)
    refine ⟨_,h ≫ₛₚ g,inferInstance,?_⟩
    intro T a
    constructor
    · rintro ⟨c,rfl⟩
      rw [← Category.assoc]
      intro j
      cases j using Fin.cases with
      | zero => exact fun t => congrFun ((zg _).mp ⟨_,rfl⟩) t
      | succ j =>
        change ∀ t, EulerGeometry.read ((c ≫ₛₚ h) ≫ₛₚ g) (s j.succ) t = 0
        intro t
        rw [EulerGeometry.read_comp]
        exact (zh _).mp ⟨c,rfl⟩ j t
    intro z
    obtain ⟨b,rfl⟩ := (zg a).mpr (funext (z 0))
    obtain ⟨c,hc⟩ := (zh b).mpr (by
      intro j
      intro t
      have v : EulerGeometry.read (b ≫ₛₚ g) (s j.succ) t = 0 := z _ t
      rw [EulerGeometry.read_comp] at v
      exact v)
    exact ⟨c,by rw [← Category.assoc,hc]⟩

#print axioms one_cut
#print axioms all_cuts
end H4.Stacks433.Plane
end
