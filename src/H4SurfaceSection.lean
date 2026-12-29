import H4SurfacePrincipal
import H4Work04ChernAvoid

/-! # 線束の切断サイクルと各成分に制限した有理関数の主因子 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel H4.LM.Bertini
namespace H4.Work.T04.Surface
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
variable {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] {x y : X}
    {l : Line X} {s : Values X}

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem span_germ (hs : l.IsSection s) (h : x ⤳ y) :
    Ideal.span {germ h (s y)} = Ideal.span {s x} := by
  obtain ⟨U,hy,a,e⟩ := hs y
  have eq : germ h (s y * ((l.frame y y)⁻¹).val) =
      s x * ((l.frame y x)⁻¹).val :=
    (congrArg (germ h) (e y hy).symm).trans ((germ_of_section h hy a).trans (e x _))
  rw [map_mul] at eq
  rw [← Ideal.span_singleton_mul_right_unit (((l.frame y y)⁻¹).isUnit.map (germ h)),eq,
    Ideal.span_singleton_mul_right_unit (Units.isUnit _)]

def data (hs : l.IsSection s) (x : X) (hx : IsUnit (s x)) : CutData x where
  eqn := s
  generic _ h := Moving.unit_germ hs h.1.le hx
  avoids := by
    obtain ⟨U,hU,a,e⟩ := hs x
    have unit : IsUnit (X.presheaf.germ U x hU a) := by rw [e]; exact hx.mul (Units.isUnit _)
    refine ⟨X.basicOpen a,(X.mem_basicOpen a x hU).mpr unit,fun y hy => ?_⟩
    have u := (X.mem_basicOpen a y (X.basicOpen_le a hy)).mp hy
    rw [e] at u
    exact isUnit_of_mul_isUnit_left u

def slice (hs : l.IsSection s) (x : X) : H4.Generic.Cycles.Cycle X :=
  if h : IsUnit (s x) then (data hs x h).cycle else 0

theorem slice_at (hs : l.IsSection s) (hx : IsUnit (s x)) (y : X) :
    slice hs x y = coefficient (s y) x := by
  rw [slice,dif_pos hx,coefficient]
  split
  · exact CutData.atPoint _ ‹_›
  · exact CutData.away _ ‹_›

theorem slice_supp (hs : l.IsSection s) (h : slice hs x y ≠ 0) : y ⋖ x := by
  by_cases u : IsUnit (s x)
  · rw [slice_at hs u,coefficient] at h
    split at h
    · assumption
    · contradiction
  · simp [slice,u] at h

theorem weight_at (hs : l.IsSection s) (hu : IsUnit (s (genericPoint X)))
    (hx : x ⋖ genericPoint X) (h : x ⤳ y) :
    slice hs (genericPoint X) x = ((colength hx.1.le (germ h (s y))).toNat : ℤ) := by
  rw [slice_at hs hu,coefficient,dif_pos hx,colength,colength,span_germ hs h]

variable (g : (LocalRing (genericPoint X))ˣ)

theorem component (x : X) :
    ∃ d : H4.Generic.Cycles.Cycle X, Principal d ∧ (∀ y, d y ≠ 0 → y ⋖ x) ∧
      ∀ w : (LocalRing x)ˣ, atGeneric x w.val = g.val → DivOf x w d := by
  by_cases h : ∃ w : (LocalRing x)ˣ, atGeneric x w.val = g.val
  · obtain ⟨w,hw⟩ := h
    obtain ⟨d,sup,ord⟩ := finiteDivisors_of_noetherian X x w.val w.isUnit
    refine ⟨d,⟨x,w.val,w.isUnit,sup,ord⟩,sup,fun u hu => ?_⟩
    have inj : Function.Injective (atGeneric x) :=
      IsFractionRing.injective (LocalRing x) X.functionField
    rw [show u = w from Units.ext (inj (hu.trans hw.symm))]
    exact ⟨sup,ord⟩
  have zero : DivOf x 1 0 := by
    refine ⟨fun y hy => (hy rfl).elim,fun y hy => ?_⟩
    simpa using order_zero_of_unit hy.1.le 1 isUnit_one
  exact ⟨0,⟨x,1,isUnit_one,zero.1,zero.2⟩,zero.1,fun w hw => (h ⟨w,hw⟩).elim⟩

def restrictDiv (x : X) := (component g x).choose

theorem reads_restriction (y : X) (b : LocalRing y) :
    Reads g b (fun x _ => restrictDiv g x y) := by
  intro x h _ e _ w hw
  exact ((component g x).choose_spec.2.2 w hw).2 _ e

#print axioms weight_at
#print axioms reads_restriction
end H4.Work.T04.Surface
end
