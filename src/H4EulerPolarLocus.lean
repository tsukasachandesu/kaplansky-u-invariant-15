import H4EulerPolarAtlas
import H4EulerVertical

/-! # 生成された直線束の方程式による直交超平面の構成 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Work.T06
open H4.Stacks433.Homogeneous
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry.Polar
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {X Y T : Scheme.{0}} {n : ℕ}

/-- 既にある座標の前に方程式を加え、標準超平面に沿って引き戻す。 -/
theorem locus (p : X ⟶ Spec (.of k)) {L : Line X} {s : Values X} (hs : L.IsSection s)
    {a : Family X n} (ha : ∀ i, L.IsSection (a i)) (span : Spans a) :
    ∃ (D : Scheme.{0}) (j : D ⟶ X), IsClosedImmersion j ∧
      (∀ (T : Scheme.{0}) (f : T ⟶ X), EulerGeometry.read f s = 0 ↔
        ∃ g : T ⟶ D, (g ≫ₘ j) = f) ∧ (∀ t, ¬ IsUnit (s t) → t ∈ Set.range j) := by
  let b : Family X (n+1) := Fin.cons s a
  have sec (i) : L.IsSection (b i) := by
    cases i using Fin.cases with
    | zero => exact hs
    | succ i => rw [show b i.succ = a i from Fin.cons_succ ..]; exact ha _
  have gen : Spans b := by
    intro t
    obtain ⟨i,hi⟩ := span t
    exact ⟨i.succ,by rw [show b i.succ = a i from Fin.cons_succ ..]; exact hi⟩
  obtain ⟨g,⟨_,eq⟩,_⟩ := classify p sec gen
  let j := pullback.fst g (Head.embed k n)
  have spec (T : Scheme.{0}) (f : T ⟶ X) :
      EulerGeometry.read f s = 0 ↔ ∃ u : T ⟶ pullback g (Head.embed k n), (u ≫ₘ j) = f := by
    have e := eq.base f
    rw [std_read] at e
    constructor
    · intro h
      obtain ⟨v,hv⟩ := Head.factor k n (Head.zero_same e.symm h)
      exact ⟨_,pullback.lift_fst f v hv.symm⟩
    rintro ⟨u,rfl⟩
    apply Head.zero_same e
    dsimp only [j]
    rw [Category.assoc,pullback.condition,← Category.assoc]
    exact Head.first_zero _ _ _
  refine ⟨_,j,inferInstance,spec,?_⟩
  intro t ht
  obtain ⟨u,hu⟩ := (spec _ (X.fromSpecResidueField t)).mp (read_zero_of_nonunit s ht)
  refine ⟨u (genericPoint _),?_⟩
  rw [← Scheme.Hom.comp_apply,hu,Scheme.fromSpecResidueField_apply]

#print axioms locus

/-- 直交する点を、任意の試験スキーム上で表現する。 -/
theorem incidence (p : X ⟶ Spec (.of k)) (π : Y ⟶ X) {L : Line X} {M : Line Y}
    {x : Family X n} {y : Family Y n}
    (hx : ∀ i, L.IsSection (x i)) (gx : Spans x)
    (hy : ∀ i, M.IsSection (y i)) (gy : Spans y) (rep : Homogeneous.Represents π y) :
    ∃ (D : Scheme.{0}) (j : D ⟶ Y), IsClosedImmersion j ∧
      Incidence (j ≫ₘ π) x (Homogeneous.read j y) ∧
        ∀ t, ¬ IsUnit (form (Homogeneous.read π x) y t) → t ∈ Set.range j := by
  let a := Homogeneous.read π x
  have ha (i) : (L.pull π).IsSection (a i) := section_read (hx i) π
  let e : Fin ((n+1)*(n+1)) ≃ Fin (n+1) × Fin (n+1) := finProdFinEquiv.symm
  let b : Family Y ((n+1)*n+n) := fun i => y (e i).1 * a (e i).2
  have hb (i) : (M.tensor (L.pull π)).IsSection (b i) := product (hy _) (ha _)
  have gb : Spans b := by
    intro t
    obtain ⟨i,hi⟩ := gy t
    obtain ⟨j,hj⟩ := gx.base π t
    obtain ⟨u,hu⟩ := e.surjective (i,j)
    refine ⟨u,?_⟩
    dsimp only [b]
    rw [hu]
    exact hi.mul hj
  obtain ⟨D,j,c,spec,zero⟩ := locus (π ≫ₘ p) (regular ha hy) hb gb
  refine ⟨D,j,c,⟨?_,?_⟩,zero⟩
  · have h := (spec D j).mpr ⟨𝟙 _,Category.id_comp _⟩
    rw [form_base] at h
    rw [Homogeneous.read_comp]
    exact h
  intro T f N v hv gen z
  obtain ⟨g,⟨hg,he⟩,uniq⟩ := rep T f N v hv gen
  have h : EulerGeometry.read g (form a y) = 0 := by
    rw [form_base,show Homogeneous.read g a = Homogeneous.read f x by
      rw [← hg,Homogeneous.read_comp]]
    exact form_zero _ he.symm z
  obtain ⟨u,hu⟩ := (spec T g).mp h
  refine ⟨u,⟨by rw [← Category.assoc,hu,hg],by rw [← Homogeneous.read_comp,hu]; exact he⟩,?_⟩
  rintro w ⟨hw,sw⟩
  apply (cancel_mono j).mp
  rw [hu]
  exact uniq (w ≫ₘ j) ⟨by rw [Category.assoc,hw],by rw [Homogeneous.read_comp]; exact sw⟩

#print axioms incidence

end H4.Stacks433.EulerGeometry.Polar
end
