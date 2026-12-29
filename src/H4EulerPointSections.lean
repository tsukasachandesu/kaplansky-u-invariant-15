import H4EulerPointEquation
import H4EulerPointChain
import H4EulerRayColumns

/-! # 超平面束の実際の切断と局所パラメータの分離 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.EulerGeometry.Rays H4.Work.T17
variable {F : Type} [Field F] {f : K₀ →+* F}
    {D : Source (Family.proj f)} {r : Col → (D.Y ⟶ (bundle f).Y)}
    (p : ProductOver (bundle f) D r) (c : Scales f)

section
variable {X : Scheme.{0}} {L : Line X} {a b : Values X}

private theorem add_section (ha : L.IsSection a) (hb : L.IsSection b) :
    L.IsSection (fun x => a x + b x) := by
  let s : Bool → Values X := fun i => if i then a else b
  have h : ∀ i, L.IsSection (s i) := by
    intro i
    cases i
    · exact hb
    · exact ha
  simpa only [Fintype.sum_bool,s,↓reduceIte,Bool.false_eq_true] using Polar.sum_sections h

private theorem sub_section (ha : L.IsSection a) (hb : L.IsSection b) :
    L.IsSection (fun x => a x - b x) := by
  simpa only [sub_eq_add_neg,Pi.neg_apply] using add_section ha (Polar.negative hb)

private theorem scale_section (v : X ⟶ Spec (.of F)) (d : F) (ha : L.IsSection a) :
    L.IsSection (fun x => constAt v x d * a x) := by
  intro x
  have h : GermAt x (fun y => constAt v y d) := ⟨⊤,trivial,Segre.read v d,fun _ _ => rfl⟩
  simpa only [mul_assoc] using h.mul (ha x)
end

variable (r : Col → (D.Y ⟶ (bundle f).Y))

abbrev lineAt (i : Col) : Line D.Y := (hyperplane f).pull (r i)
def cut (a : Slot) : Values D.Y := fun x => a.eqn (columns r c x a.col)

theorem raw_section (i : Col) (j : V) :
    (lineAt r i).IsSection (fun x => raw r x i j) := by
  have h := Split.regular_vector (here r i) j
  rw [here,Split.project,Line.pull_comp,Line.pull_comp] at h
  exact h

theorem left_section (i j : Col) :
    (lineAt r i).IsSection (fun x => (columns r c x i).x j) :=
  add_section (scale_section (baseMap D) (c.a j) (raw_section r i (lo j)))
    (scale_section (baseMap D) (c.b j) (raw_section r i (hi j)))

theorem right_section (i j : Col) :
    (lineAt r i).IsSection (fun x => (columns r c x i).y j) :=
  sub_section (scale_section (baseMap D) (c.a j) (raw_section r i (lo j)))
    (scale_section (baseMap D) (c.b j) (raw_section r i (hi j)))

theorem sections (a : Slot) : (lineAt r a.col).IsSection (cut c r a) := by
  cases a with
  | left i j => exact left_section c r i j
  | right i j => exact right_section c r i j
  | extra i k =>
    fin_cases k
    · exact right_section c r i i
    · exact raw_section r i (last 1)
    · exact raw_section r i (last 2)

#print axioms sections

open IsLocalRing Motion

theorem reduce_point :
    Spec.map (CommRingCat.ofHom (Motion.reduce F)) (ptOf F) = ptOf (DualNumber F) := by
  have hl : IsLocalHom (Motion.reduce F) :=
    ⟨fun _ h => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h⟩
  exact PrimeSpectrum.ext (maximalIdeal_comap (Motion.reduce F))

theorem axis_units {u : Spec (.of F) ⟶ D.Y}
    (hu : Realizes r (RingHom.id F) (c.axes (RingHom.id F)) u) (i : Col) :
    IsUnit ((columns r c (u (ptOf F)) i).x i) := by
  obtain ⟨w,hw⟩ := column_eval r c hu i
  rw [Scales.axes,Scales.read_write] at hw
  apply (isUnit_map_iff (atClosed u) _).mp
  have e := congrArg (fun v : Column F => v.x i) hw
  simp only [Column.map,Column.mul,Column.axis,↓reduceIte,mul_one] at e
  rw [e]
  exact w.isUnit

theorem separation_at {a : Slot} (ha : a ∈ Slot.all) {t : Spec (.of (DualNumber F)) ⟶ D.Y}
    (ht : Realizes r (Motion.base F) (moving c a) t) :
    Separates (columns r c (t (ptOf (DualNumber F)))) F ⊥ a := by
  let z := t (ptOf (DualNumber F))
  let g := atClosed t
  have coord (b : Slot) : ∃ w : (DualNumber F)ˣ,
      g (entry (columns r c z) b) = w.val * b.param (move F a b.col) := by
    obtain ⟨w,hw⟩ := column_eval r c ht b.col
    rw [moving,Scales.read_write] at hw
    refine ⟨w,?_⟩
    rw [entry,← Slot.param_map,show Column.map g (columns r c z b.col) = _ from hw,Slot.param_mul]
  obtain ⟨w,h⟩ := coord a
  rw [detects F a ha] at h
  refine ⟨g,inferInstance,bot_le,?_,?_,?_⟩
  · rw [h]
    intro e
    have eq : (DualNumber.eps : DualNumber F) = 0 :=
      w.isUnit.mul_right_inj.mp (by rw [e,mul_zero])
    exact one_ne_zero (α:=F) (congrArg TrivSqZeroExt.snd eq)
  · rw [h]
    exact Ideal.mul_mem_left _ _ (LocalCut.dual_zero.mpr rfl)
  intro b hb e
  obtain ⟨v,hv⟩ := coord b
  rw [hv,kills F a ha b hb e,mul_zero]

theorem separate (p : ProductOver (bundle f) D r) {u : Spec (.of F) ⟶ D.Y}
    (hu : Realizes r (RingHom.id F) (c.axes (RingHom.id F)) u)
    (a : Slot) (ha : a ∈ Slot.all) : Separates (columns r c (u (ptOf F))) F ⊥ a := by
  obtain ⟨t,ht⟩ := moving_point p c a
  have e := congrArg (fun b : Spec (.of F) ⟶ D.Y => b (ptOf F)) (motion_at_axis p c ht hu)
  change t (Spec.map (CommRingCat.ofHom (Motion.reduce F)) (ptOf F)) = u (ptOf F) at e
  rw [reduce_point] at e
  rw [← e]
  exact separation_at c r ha ht

#print axioms axis_units
#print axioms separate

end H4.Stacks433.Two.Ground.PointCut
end
