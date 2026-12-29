import H4Eq8PencilDegree
import H4HironakaIAS
import H4EulerPlaneKernel
import H4TowerDeltaInitial

/-! # 式 (8) の次数公式による初期体の二合同式

点上の負次数では、正次元の源の次数が零なので、生成元はすべて v 倍になる。
次数 -3, -6 でこれを反復し、六直線の判定に必要な二つの特性数を法 8 で読む。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.LM.BaseChange
open H4.Work.T09 H4.Work.T09.Seed H4.Work.T10 H4.Work.T10.Family
open H4.Stacks433.Eighth.ComplexModel H4.Stacks433.Two.Ground.TopNumbers
open H4.Stacks433.Two.Ground.Rational
namespace H4.Stacks433.EulerGeometry.Lines
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- 点では負次数の補正群がすべて v 倍である。 -/
theorem point_multiples (d : ℤ) (hd : d < 0) :
    ((moduleAt 0).M d).toAddSubgroup = (moduleAt 0).multiples d := by
  refine le_antisymm ((moduleAt 0).M_le d _ ?_ le_rfl) ((moduleAt 0).multiples_le d)
  intro W hw
  have zero : W.degree = 0 := by
    by_contra ne
    have h := (pointCodim_image W ne).trans hw
    have e : W.image = genericPoint (spaces 0).Y := Subsingleton.elim (α := ↥pt) _ _
    rw [pointCodim, e, sub_self] at h
    exact hd.ne h.symm
  have h := Pencil.Deformation.pencil_degree d (IAS.resolution (spaces 0).p (spaces 0).qp) W hw
  rw [zero, zero_zsmul, sub_zero] at h
  exact h

/-- 三次元の一次補正は偶数。 -/
theorem point_three (W : Variety) (hd : W.dim = 3) : 4 * number₃ W = 0 := by
  have m := point_gen W
  rw [hd] at m
  obtain ⟨y, _, e⟩ := (point_multiples (-3) (by decide)).le m
  rw [number₃, ← e]
  change 4 * coeff 0 [] ((-2 : ℤ) • y.1) = 0
  rw [map_zsmul, zsmul_eq_mul, ← mul_assoc, show (4 : ZMod 8) * ↑(-2 : ℤ) = 0 by decide, zero_mul]

/-- 六次元の二次補正は 4 の倍数。 -/
theorem point_six (W : Variety) (hd : W.dim = 6) : 2 * number₆ W = 0 := by
  have m := point_gen W
  rw [hd] at m
  obtain ⟨y, hy, e⟩ := (point_multiples (-6) (by decide)).le m
  obtain ⟨z, _, rfl⟩ := (point_multiples (-3) (by decide)).le hy
  change timesV _ (timesV _ z) = _ at e
  rw [Truncated.square] at e
  rw [number₆, ← e]
  change 2 * coeff 0 [] ((4 : ℤ) • z.1) = 0
  rw [map_zsmul, zsmul_eq_mul, ← mul_assoc, show (2 : ZMod 8) * ↑(4 : ℤ) = 0 by decide, zero_mul]

local notation "ι₀" => RingHom.id Kap15.K₀
variable (τ : Symmetric.F →+* ℂ)

/-- 初期体の通常成分を一般ファイバーに移した写像の核で、第 2 行と第 8 行を同時に読む。 -/
theorem kernel_congruences :
    ∀ x ∈ (Two.Ground.group ι₀).M 2, Initial.h 8 x.1 = 0 →
      (Direct.read (topTests τ) 2 (baseRes ι₀ (H4.CommonField.root τ) 8 x.2.1)).val % 4 = 0 ∧
      Direct.read (topTests τ) 8 (baseRes ι₀ (H4.CommonField.root τ) 8 x.2.2) = 0 := by
  intro x hx hz
  obtain ⟨y, _, _, _, e⟩ := kernel_profile τ hx hz
  exact e.mpr (profile_iff.mpr ⟨point_three, point_six⟩ _ (productMap y).property)

/-- 切断積に限らず、初期体の補正群全体が初期条件を満たす。 -/
theorem initial_seed (x : Family.M₂ (@D5.terms @D5.allModels) ι₀) :
    H4.CommonField.raw (@D5.terms @D5.allModels) (topTests τ)
      (σ := H4.CommonField.root τ) rfl x ∈ seedGroup := by
  exact (top_criterion τ).mpr (kernel_congruences τ) x

/-- 塔の整数次数による初期条件。 -/
theorem initial_delta : TowerDelta.Initial := by
  obtain ⟨t⟩ := H4.CommonField.generic
  exact (TowerDelta.initial_iff t).mp fun x hx h => (kernel_congruences t x hx h).2

/-- 式 (9) の `previous` に使う帰納の初期値。 -/
theorem initial_sum (x : Family.M₂ (@D5.terms @D5.allModels) ι₀) :
    reading ι₀ 8 x.val.2.2 + 4 * reading ι₀ 1 x.val.1 = 0 := by
  obtain ⟨t⟩ := H4.CommonField.generic
  have z := TowerScalar.value_seed (σ := H4.CommonField.root t) (τ := t) rfl x (initial_seed t x)
  have e (i : Fin 20) (a : CH (model ι₀) 8) :
      TowerScalar.test (σ := H4.CommonField.root t) (τ := t) (f := ι₀) rfl i a = reading ι₀ i a :=
    read_closed ι₀ (H4.CommonField.root t) i a
  rw [← e, ← e]
  exact z

#check @kernel_congruences
#check @initial_seed
#check @initial_delta
#check @initial_sum
#print axioms point_multiples
#print axioms point_three
#print axioms point_six
#print axioms kernel_congruences
#print axioms initial_seed
#print axioms initial_delta
#print axioms initial_sum
end H4.Stacks433.EulerGeometry.Lines
end
