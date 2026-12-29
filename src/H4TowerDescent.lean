import H4TowerAffine
import H4RationalSquare

/-! # 異方的な場合と余次元 2 の像
拡大後の類が基礎体由来の類と偶数倍の和であれば、それ自体が基礎体由来になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15 Kap15.LowFlag
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.IncidenceChart
open H4.LM H4.LM.BaseChange H4Coordinates H4Coordinates.Cuts QuadricCycle.Chart
open H4.Work.T10 H4.Work.T10.Family
namespace H4.Tower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000

attribute [local instance] noethStage H4.Work.T09.Direct.integral_model
variable {F : Type} [Field F] (f : K₀ →+* F) {n : ℕ}
    (a : Fin (n+8) → F) (ha : ∀ i, a i ≠ 0)


include ha in
theorem test_zero_of_isotropic
    (hi : ¬ Aniso (extForm a (parameter f))) (m : ℤ) :
    degree (testScheme f a) m 2 = ⊥ := by
  let := (Spec.preimage (parameter f)).hom.toAlgebra
  have := charZero_stage f
  have : CharZero (model f).functionField := charZero_of_injective_algebraMap
    (algebraMap F (model f).functionField).injective
  exact Pencil.degree_two_zero (Pencil.affine_of_isotropic _ (ext_ne a (parameter f) ha) hi) m

local notation "δ" => algebraMap F (Chart (m:=n+5) a)

section

variable [Fact (∀ t : ChartFrac F (n+5), t^2 ≠ radicand (m:=n+5) a + 0*t)]
    [IsIntegral (projective a)]

include ha in
theorem descends_of_isotropic (hi : ¬ Aniso (extForm a (parameter f))) (m : ℤ)
    (y : degree (model ((δ).comp f)) m 2) :
    ∃ x : degree (model f) m 2, baseRes f δ m x.val = y.val := by
  obtain ⟨z,hz⟩ := affine_test f a ha m y
  have h : z.val = 0 := (le_of_eq (test_zero_of_isotropic f a ha hi m)) z.property
  obtain ⟨x,hx⟩ := hz 1 (by rw [one_smul]; exact h)
  exact ⟨x,by simpa only [one_smul] using hx⟩

include ha in
theorem descends_iff_mod_two (m : ℤ) (y : degree (model ((δ).comp f)) m 2) :
    (∃ x : degree (model f) m 2, baseRes f δ m x.val = y.val) ↔
    ∃ (x : degree (model f) m 2) (z : degree (model ((δ).comp f)) m 2),
      y.val = baseRes f δ m x.val + z.val + z.val := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,0,?_⟩
    change _ = _ + 0 + 0
    rw [hx,add_zero,add_zero]
  · rintro ⟨x,z,e⟩
    obtain ⟨w,hw⟩ := twice_descends f a ha m z
    refine ⟨x + w,?_⟩
    change baseRes f δ m (x.val + w.val) = _
    rw [map_add,hw,e,two_zsmul]
    exact (add_assoc _ _ _).symm

include ha in
theorem failure (m : ℤ) (y : degree (model ((δ).comp f)) m 2)
    (h : ¬ ∃ x : degree (model f) m 2, baseRes f δ m x.val = y.val) :
    Aniso (extForm a (parameter f)) ∧
      ∃ z : degree (testScheme f a) m 2, z.val ≠ 0 ∧ (2 : ℤ) • z.val = 0 := by
  obtain ⟨z,hz⟩ := affine_test f a ha m y
  refine ⟨of_not_not (fun hi => h (descends_of_isotropic f a ha hi m y)),z,?_,twice_test f a ha m z⟩
  intro he
  exact h (by simpa only [one_smul] using hz 1 (by rw [one_smul,he]))

#print axioms descends_of_isotropic
#print axioms descends_iff_mod_two
#print axioms failure
end
end H4.Tower
end
