import H4BTop
import H4D5Canonical
import H4Work09GrCongruences

/-! # 初期段　Gr の合同式を満たす三成分と一次項の加法部分群 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.IAS H4.LM.Corrected H4.LM.Truncated H4.Work.T10
open H4.Work.T09.Seed H4.Work.T09.GrNumbers H4.Work.T10.Family
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] H4.Work.T10.Family.noethStage H4.Work.T10.Family.stageIntegral
local notation "ι₀" => RingHom.id K₀

variable (m : Tests)

def fiveGroup : AddSubgroup (CH Gr.fiber 8) where
  carrier := {a | ∃ z ∈ degree Gr.scheme 0 8, a = toFiber z ∧ 2 ∣ odd8 (fun i => m.p8 i z)}
  zero_mem' := ⟨0,AddSubgroup.zero_mem _,by simp [toFiber],by simp [odd8]⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl,pa⟩ ⟨b,hb,rfl,pb⟩
    refine ⟨a+b,AddSubgroup.add_mem _ ha hb,by simp [toFiber],?_⟩
    simp only [odd8,map_add] at *
    omega
  neg_mem' := by
    rintro _ ⟨a,ha,rfl,pa⟩
    refine ⟨-a,AddSubgroup.neg_mem _ ha,by simp [toFiber],?_⟩
    simp only [odd8,map_neg] at *
    omega

def twoGroup : AddSubgroup (Carrier Gr.fiber) where
  carrier := {a | ∃ x ∈ degree Gr.scheme 0 2, ∃ y ∈ degree Gr.scheme 0 5, ∃ z ∈ degree Gr.scheme 0 8,
    a = (toFiber x,toFiber y,toFiber z) ∧
    2 ∣ m.p11 x + sum5 (fun i => m.p5 i y) ∧
    8 ∣ H4.Work.T09.GrNumbers.Z (fun i => m.p8 i z) + 4*(m.p11 x - m.p2 x)}
  zero_mem' := by
    refine ⟨0,AddSubgroup.zero_mem _,0,AddSubgroup.zero_mem _,0,AddSubgroup.zero_mem _,?_⟩
    simp [toFiber,sum5,H4.Work.T09.GrNumbers.Z]
    rfl
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,c,hc,rfl,h,k⟩ ⟨x,hx,y,hy,z,hz,rfl,h',k'⟩
    refine ⟨a+x,AddSubgroup.add_mem _ ha hx,b+y,AddSubgroup.add_mem _ hb hy,
      c+z,AddSubgroup.add_mem _ hc hz,by simp [toFiber],?_,?_⟩
    · simp only [sum5,map_add] at h h' ⊢
      omega
    · simp only [H4.Work.T09.GrNumbers.Z,map_add] at k k' ⊢
      omega
  neg_mem' := by
    rintro _ ⟨a,ha,b,hb,c,hc,rfl,h,k⟩
    refine ⟨-a,AddSubgroup.neg_mem _ ha,-b,AddSubgroup.neg_mem _ hb,
      -c,AddSubgroup.neg_mem _ hc,by simp [toFiber],?_,?_⟩
    · simp only [sum5,map_neg] at h ⊢
      omega
    · simp only [H4.Work.T09.GrNumbers.Z,map_neg] at k ⊢
      omega

theorem even_five {a : CH (model ι₀) 8} (ha : a ∈ chow (model ι₀) 8) :
    Initial.h 8 ((-2 : ℤ) • a) ∈ fiveGroup m := by
  obtain ⟨z,hz,ez⟩ := Gr.chow_onto 8 (h_chow 8 ha)
  refine ⟨(-2 : ℤ) • z,AddSubgroup.zsmul_mem _ hz _,?_,?_⟩
  · rw [map_zsmul,← ez]
    simp only [toFiber,map_zsmul,AddMonoidHom.comp_apply]
  · simp only [odd8,map_zsmul,smul_eq_mul]
    omega

theorem four_two {a : CH (model ι₀) 8} (ha : a ∈ chow (model ι₀) 8) :
    (0,0,Initial.h 8 ((4 : ℤ) • a)) ∈ twoGroup m := by
  obtain ⟨z,hz,ez⟩ := Gr.chow_onto 8 (h_chow 8 ha)
  refine ⟨0,AddSubgroup.zero_mem _,0,AddSubgroup.zero_mem _,
    (4 : ℤ) • z,AddSubgroup.zsmul_mem _ hz _,?_,by simp [sum5],?_⟩
  · rw [map_zsmul,← ez]
    simp [toFiber]
  · simp only [H4.Work.T09.GrNumbers.Z,map_zsmul,smul_eq_mul,map_zero]
    omega

private theorem tail_dvd (a : Fin 14 → ℤ) (h : 2 ∣ odd8 a) :
    8 ∣ H4.Work.T09.GrNumbers.Z (fun i => -2 * a i) := by
  obtain ⟨k,hk⟩ := h
  unfold odd8 at hk
  refine ⟨-k - (a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 +
    a 9 + a 10 + a 11 + a 12 + a 13),?_⟩
  unfold H4.Work.T09.GrNumbers.Z
  linear_combination -4 * hk

theorem tail_two {a : CH (model ι₀) 8} (ha : a ∈ chow (model ι₀) 5)
    {b : CH (model ι₀) 8} (hb : Initial.h 8 b ∈ fiveGroup m) :
    (0,Initial.h 8 ((-2 : ℤ) • a),Initial.h 8 ((-2 : ℤ) • b)) ∈ twoGroup m := by
  obtain ⟨y,hy,ey⟩ := Gr.chow_onto 5 (h_chow 5 ha)
  obtain ⟨z,hz,ez,h⟩ := hb
  refine ⟨0,AddSubgroup.zero_mem _,(-2 : ℤ) • y,AddSubgroup.zsmul_mem _ hy _,
    (-2 : ℤ) • z,AddSubgroup.zsmul_mem _ hz _,?_,?_,?_⟩
  · rw [map_zsmul,map_zsmul,← ey,ez]
    simp [toFiber]
  · simp only [sum5,map_zsmul,smul_eq_mul,map_zero]
    omega
  · simpa only [map_zsmul,smul_eq_mul,map_zero,sub_self,mul_zero,add_zero] using
      tail_dvd (fun i => m.p8 i z) h

#print axioms tail_two
end H4.Stacks433.B
end
