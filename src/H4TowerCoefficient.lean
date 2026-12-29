import H4TowerDescent
import H4CommonComponents
import H4Work10CoordinatesInitial

/-! # 余次元 2 の降下で必要な係数
各二次曲面の関数体への一段では像の商を 2 が消す。
従って法 2 で戻る個々の整数類は整数のまま戻せる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.IncidenceChart
open H4.LM H4.LM.BaseChange H4Coordinates QuadricCycle.Chart
open H4.Work.T10 H4.Work.T10.Family
namespace H4.Tower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000
attribute [local instance] noethStage H4.Work.T09.Direct.integral_model

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (g : F →+* E)

theorem base_degree (m : ℤ) {d : ℕ} {x : CH (model f) m} (hx : x ∈ degree _ m d) :
    baseRes f g m x ∈ degree _ m d := by
  have : Flat (modelMap f g rfl) :=
    MorphismProperty.of_isPullback (model_square f g rfl).flip (Gr.fpqc_field g).1.2
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨pullCycle (modelMap f g rfl) z,?_,rfl⟩
  intro t ht
  rw [pull_value] at ht
  split at ht
  · next h =>
    rw [CommonField.coheight_generic _ t h]
    exact hz _ ht
  · exact (ht rfl).elim

theorem base_reduce (m : ℤ) (x : CH (model f) 0) :
    baseRes f g m (reduce m x) = reduce m (baseRes f g 0 x) := by
  obtain ⟨z,rfl⟩ := cl_surj 0 x
  rfl

theorem degree_lift {X : Scheme.{0}} {m : ℤ} {d : ℕ} (x : degree X m d) :
    ∃ y : degree X 0 d, reduce m y.val = x.val := by
  obtain ⟨w,hw,e⟩ := x.property
  exact ⟨⟨cl 0 w,_,hw,rfl⟩,e⟩

theorem reduce_degree {X : Scheme.{0}} (m : ℤ) {d : ℕ} (y : degree X 0 d) :
    reduce m y.val ∈ degree X m d := by
  obtain ⟨w,hw,e⟩ := y.property
  rw [←e]
  exact ⟨_,hw,rfl⟩

def Onto (m : ℤ) : Prop :=
  ∀ y : degree (model (g.comp f)) m 2, ∃ x : degree (model f) m 2, baseRes f g m x.val = y.val

theorem onto_mod (h : Onto f g 0) (m : ℤ) : Onto f g m := by
  intro y
  obtain ⟨b,hb⟩ := degree_lift y
  obtain ⟨a,ha⟩ := h b
  refine ⟨⟨_,reduce_degree m a⟩,?_⟩
  change baseRes f g m (reduce m a.val) = _
  rw [base_reduce,ha,hb]

variable {n : ℕ} (a : Fin (n+8) → F) (ha : ∀ i, a i ≠ 0)
local notation "μ" => algebraMap F (Chart (m:=n+5) a)
variable [Fact (∀ t : ChartFrac F (n+5), t^2 ≠ radicand (m:=n+5) a + 0*t)]
    [IsIntegral (projective a)]

include ha in
theorem descends_of_reduction (y : degree (model ((μ).comp f)) 0 2)
    (x : degree (model f) 2 2) (h : baseRes f μ 2 x.val = reduce 2 y.val) :
    ∃ w : degree (model f) 0 2, baseRes f μ 0 w.val = y.val := by
  obtain ⟨u,hu⟩ := degree_lift x
  have hm : y.val - baseRes f μ 0 u.val ∈ degree _ 0 2 :=
    (degree _ 0 2).sub_mem y.property (base_degree f μ 0 u.property)
  have he : reduce 2 (y.val - baseRes f μ 0 u.val) = 0 := by
    rw [map_sub,← base_reduce,hu,h,sub_self]
  have un := uniform_of_dimension_formula (Low.graded_of_finiteType (proj ((μ).comp f)))
  obtain ⟨z,hz,h2⟩ := (reduce_exact_degree un 2 _ hm).mp he
  obtain ⟨v,hv⟩ := twice_descends f a ha 0 ⟨z,hz⟩
  refine ⟨v+u,?_⟩
  change baseRes f μ 0 (v.val + u.val) = _
  rw [map_add,hv]
  exact (sub_eq_iff_eq_add.mp h2).symm

include ha in
theorem onto_iff_two : Onto f μ 0 ↔ Onto f μ 2 := by
  refine ⟨fun h => onto_mod f μ h 2,?_⟩
  intro h y
  obtain ⟨x,hx⟩ := h ⟨_,reduce_degree 2 y⟩
  exact descends_of_reduction f a ha y x hx

#print axioms base_degree
#print axioms descends_of_reduction
#print axioms onto_iff_two
end H4.Tower
end
