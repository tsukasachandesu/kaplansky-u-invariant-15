import H4TowerScalarStep

/-! # 旗の二種類の生成元と、線形切断の第八行
旗では余次元 8 の源を検査する必要がない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.LM.BaseChange H4.Work.T09 H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Work.T10 H4.Work.T10.Family H4.Work.T17 H4.CommonField
open H4.Stacks433.Eighth.ComplexModel
namespace H4.Stacks433.TowerScalar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
attribute [local instance] noethStage stageIntegral
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}
    {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ} {ρ : E →+* ℂ}

variable (h : σ.comp f = H4.CommonField.root τ)

theorem flag_iff :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) f, 2 * value h x.val = 0) ↔
    (∀ a : Source (proj f), codim a = 2 →
      2 * test h 8 (D5.terms @D5.allModels f a).2 = 0) ∧
    (∀ a : Source (proj f), codim a = 5 →
      4 * test h 8 (D5.terms @D5.allModels f a).1 = 0) := by
  let t := D5.terms @D5.allModels f
  let C := corrected t
  have mem (a : Source (proj f)) {d : ℤ} (ha : codim a = d) : C.gen a ∈ C.M d :=
    Submodule.subset_span ⟨a,0,by decide,by simpa using ha,by simp⟩
  have five (a : Source (proj f)) :
      2 * value h (C.v (C.gen a)) = -(4 * test h 8 (t a).1) := by
    rw [show C.v = timesV _ from rfl,value_v]
    change 2 * (-2 * test h 8 (t a).1) = _
    ring
  constructor
  · intro all
    refine ⟨fun a ha => ?_,fun a ha => ?_⟩
    · exact (twice_value h (C.gen a)).symm.trans
        (all ((identify t).symm ⟨C.gen a,mem a ha⟩))
    · have hu := all ((identify t).symm ⟨C.v (C.gen a),C.v_mem 2 (mem a ha)⟩)
      exact neg_eq_zero.mp ((five a).symm.trans hu)
  rintro ⟨two,five'⟩ x
  let a : Carrier (model f) →+ ZMod 8 :=
    AddMonoidHom.mk' (fun y => 2 * value h y) (by intros; rw [map_add,mul_add])
  suffices sub : (C.M 2).toAddSubgroup ≤ a.ker from sub (identify t x).property
  refine C.M_le 2 _ (fun y hy => ?_) ?_
  · exact (twice_value h (C.gen y)).trans (two y hy)
  rintro _ ⟨w,hw,rfl⟩
  suffices sub : (C.M 5).toAddSubgroup ≤ (a.comp C.v.toAddMonoidHom).ker from sub hw
  refine C.M_le 5 _ (fun y hy => ?_) ?_
  · exact (five y).trans (by rw [show 4 * test h 8 (t y).1 = 0 from five' y hy,neg_zero])
  rintro _ ⟨y,_,rfl⟩
  change 2 * value h (timesV _ (timesV _ y)) = 0
  rw [value_square, ← mul_assoc, show (2:ZMod 8)*4 = 0 by decide, zero_mul]

/-- 式 (10) の評価に必要な整数。D(z) は偶性だけ、Z(u) は法 4 だけ使う。
    p と t はそれぞれ平面と点で評価した第二補正の第八行。 -/
theorem slice {L K : Type} [Field L] [Field K]
    {l : K₀ →+* L} {k : K₀ →+* K} {s : L →+* ℂ} {r : K →+* ℂ}
    (hl : s.comp l = H4.CommonField.root τ) (hk : r.comp k = H4.CommonField.root τ)
    (z : Family.M₂ (@D5.terms @D5.allModels) f) (u : Family.M₂ (@D5.terms @D5.allModels) k) (γ : Carrier (model l))
    (p : ZMod 8)
    (even : 4 * test h 1 z.val.1 = 0)
    (section_eq : test h 8 z.val.2.2 = 2 * p + 22 * test hl 8 γ.2.1)
    (plane_eq : test hk 8 u.val.2.2 = p + 12 * test hl 8 γ.2.1) :
    value h z.val = 2 * value hk u.val + value hl (timesV _ γ) := by
  rw [twice_value,value_v,plane_eq]
  change test h 8 z.val.2.2 + 4 * test h 1 z.val.1 = _
  rw [even,section_eq]
  ring

/-- 整数係数での補正 22 と 12 は、法 8 と法 4 ではそれぞれ −2 と 0。 -/
theorem slice_mod (p t : ZMod 8) :
    2 * p + 22 * t = 2*p - 2*t ∧ 2 * (p + 12 * t) = 2*p := by
  revert p t
  decide

/-- 式 (10) から必要な点の値。平面の比較は二倍してからでよく、
    旗での余次元 8 の生成元も、平面の補正 12 の値も入力しない。 -/
theorem point_of_slice {L K : Type} [Field L] [Field K]
    {l : K₀ →+* L} {k : K₀ →+* K} {s : L →+* ℂ} {r : K →+* ℂ}
    (hl : s.comp l = H4.CommonField.root τ) (hk : r.comp k = H4.CommonField.root τ)
    (z : Family.M₂ (@D5.terms @D5.allModels) f) (u : Family.M₂ (@D5.terms @D5.allModels) k) (γ : Carrier (model l))
    (p : ZMod 8) (base : value h z.val = 0) (flag : 2 * value hk u.val = 0)
    (section_eq : value h z.val = 2 * p - 2 * test hl 8 γ.2.1)
    (plane_eq : 2 * test hk 8 u.val.2.2 = 2 * p) :
    2 * test hl 8 γ.2.1 = 0 := by
  rw [twice_value,plane_eq] at flag
  rw [section_eq,flag,zero_sub] at base
  exact neg_eq_zero.mp base

#check flag_iff
#check slice
#print axioms flag_iff
#print axioms slice
#print axioms slice_mod
#print axioms point_of_slice
end H4.Stacks433.TowerScalar
end
