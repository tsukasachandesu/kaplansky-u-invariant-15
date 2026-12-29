import H4Work10CoordinatesLayers

/-! # 分裂後の部分加群への所属と通常の e₅ 係数 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Kaplansky
open H4.Generic.Cycles H4.LM H4.LM.Corrected H4.LM.Truncated H4.Initial
namespace H4.Work.T10
open H4.Initial.Incidence.AmbientBasis
attribute [local instance] H4.Initial.Incidence.ambientModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {P : Scheme.{0}} [IsIntegral P] {k : Type} [Field k]
    {p : P ⟶ Spec (.of k)} [LocallyOfFiniteType p] {t : Terms p}
    (b : Basis Label Z8 (CH P 8)) (e : Label → Carrier P)
    (mem : ∀ i, e i ∈ (corrected t).M (i.degree : ℤ)) (red : ∀ i, (e i).1 = b i)
    {u : H4.Initial.Incidence} (d : u.AmbientBasis)
    (f : Carrier P →+ u.A) (on_e : ∀ i, f (e i) = d.e i)
    (on_v : ∀ a, f (timesV P a) = u.A.v * f a)
    {r : Resolution p}

omit [IsIntegral P] in
include on_e in
theorem lift_in_span (n : ℕ) (z : CH P 8) : f (liftAt b e n z) ∈ d.frame.M := by
  rw [liftAt,map_sum]
  apply Submodule.sum_mem
  intro i _
  split
  · rw [map_nsmul,on_e]
    exact d.frame.M.toAddSubgroup.nsmul_mem (d.lift i).property _
  · rw [map_zero]; exact zero_mem _

include mem red on_e on_v in
/-- 次数 8 の核を使わず、補正次数 2 の全体を選んだ持ち上げの部分加群に入れる。 -/
theorem in_span (h₂ : (corrected t).Formula r 2) (h₅ : (corrected t).Formula r 5)
    (x : (corrected t).M 2) : f x.val ∈ d.frame.M := by
  obtain ⟨y,z,eq⟩ := two_layers b e mem red h₂ h₅ x
  rw [eq,map_add,map_add,on_v,on_v,on_v]
  have v {a : u.A} (h : a ∈ d.frame.M) : u.A.v * a ∈ d.frame.M :=
    d.frame.M.smul_mem R.v h
  have l := lift_in_span b e d f on_e
  exact add_mem (add_mem (l _ _) (v (l _ _))) (v (v (l _ _)))

include mem red on_e on_v in
theorem valid_two (h₂ : (corrected t).Formula r 2) (h₅ : (corrected t).Formula r 5)
    (x : (corrected t).M 2) : Valid (d.coords (f x.val)) := by
  let y : d.frame.M := ⟨_,in_span b e mem red d f on_e on_v h₂ h₅ x⟩
  exact (valid_range _).mpr ⟨_,(d.on_module y).symm⟩

omit [IsIntegral P] in
include on_e in
theorem read_five_lift (z : CH P 8) :
    d.coords (f (liftAt b e 5 z)) = (b.equivFun z (factor 3),0,0) := by
  rw [liftAt,map_sum,map_sum,Finset.sum_eq_single (factor 3)]
  · have h : (factor 3).degree = 5 := by rw [factor_degree]; decide
    rw [if_pos h,map_nsmul,on_e,map_nsmul,d.on_lift,if_pos (by simp [factors,factor])]
    have hp : pack 1 = (1,0,0) := by decide
    rw [hp,Prod.smul_mk,Prod.smul_mk]
    simp [nsmul_eq_mul]
  · intro i _ hi
    by_cases h : i.degree = 5
    · rw [if_pos h,map_nsmul,on_e,map_nsmul,d.on_lift,
        if_neg (fun h' => hi (factor_unique h' h)),map_zero,smul_zero]
    · rw [if_neg h,map_zero,map_zero]
  · simp

include mem red on_e on_v in
/-- vγ の読み取りには次数 5 の核だけあればよい。 -/
theorem five (h₅ : (corrected t).Formula r 5) (x : (corrected t).M 5) :
    Valid (d.coords (f (timesV P x.val))) ∧
    (bit (down (b.equivFun x.val.1 (factor 3))) ≠ 0 ↔
      (decode (d.coords (f (timesV P x.val)))).b % 2 ≠ 0) := by
  obtain ⟨z,hz⟩ := layer_eq b e mem red 5 h₅ x
  have eq : d.coords (f x.val) =
      (b.equivFun x.val.1 (factor 3),0,0) + times (d.coords (f z.val)) := by
    conv => lhs; rw [hz,map_add,map_add,on_v,read_five_lift b e d f on_e,d.coords_v]
  rw [on_v,d.coords_v,valid_times,← tail_parity_raw,eq]
  have even : ∀ a : Z8, ((-2 : Z8)*a).val % 2 = 0 := by decide
  simp only [times,Prod.mk_add_mk,zero_add,add_zero,even,iff_self,and_self]

#print axioms in_span
#print axioms five
end H4.Work.T10
end
