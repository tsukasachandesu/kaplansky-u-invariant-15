import H4BModelPairs

/-! # B1　法 8 の次数別 Chow 群から小さい係数への還元とその核 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Chow
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

variable {k : Type} [Field k] {P : Scheme.{0}}

private theorem relations_dvd (m n : ℤ) (h : m ∣ n) : relations P n ≤ relations P m := by
  obtain ⟨a,rfl⟩ := h
  apply (AddSubgroup.closure_le _).mpr
  rintro z (hp | ⟨y,rfl⟩)
  · exact AddSubgroup.subset_closure (Or.inl hp)
  · exact AddSubgroup.subset_closure (Or.inr ⟨a • y,mul_smul m a y⟩)

/-- 係数 8 から約数 m に落とす。サイクルの代表元はそのまま保つ。 -/
def residue (m : ℤ) (h : m ∣ 8) : CH P 8 →+ CH P m :=
  QuotientAddGroup.map (relations P 8) (relations P m) (AddMonoidHom.id _) (relations_dvd m 8 h)

theorem residue_mk (m : ℤ) (h : m ∣ 8) (z : H4.Generic.Cycles.Cycle P) :
    residue m h (QuotientAddGroup.mk z) = QuotientAddGroup.mk z :=
  QuotientAddGroup.map_mk (relations P 8) (relations P m) (AddMonoidHom.id _) (relations_dvd m 8 h) z

theorem residue_reduce (m : ℤ) (h : m ∣ 8) (x : CH P 0) :
    residue m h (reduce 8 x) = reduce m x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [reduce_mk, reduce_mk, residue_mk]

theorem residue_zero (m : ℤ) (h : m ∣ 8) (y : CH P 8) :
    residue m h (m • y) = 0 := by
  rw [map_zsmul,multiple_zero]

variable [IsIntegral P] (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    [QuasiCompact p] [CompactSpace P]

def level (P : Scheme.{0}) [IsIntegral P] (d : ℤ) : ℤ :=
  ((Order.height (genericPoint P)).toNat : ℤ) - d

theorem in_chow (d : ℤ) (a : group p (level P d)) :
    inCH p 8 _ a ∈ chow P d := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [inCH_mk]
  apply Low.of_primes (chow P d)
  intro x hx
  have e : dim p x = level P d := (cycles (fieldBase k) p _ z).property x hx
  rw [dim_height,level] at e
  exact AddSubgroup.subset_closure ⟨x,by unfold pointCodim; omega,rfl⟩

theorem chow_range (d : ℤ) : chow P d = (inCH p 8 (level P d)).range := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    have e : dim p x = level P d := by
      rw [dim_height,level,← hx,pointCodim]
      omega
    rw [← e]
    exact ⟨_,inCH_point p 8 x⟩
  · rintro _ ⟨a,rfl⟩
    exact in_chow p d a

include p in
/-- 全次数の Chow 群で得た m 分の一を、指定された余次元へ射影する。 -/
theorem residue_exact (m : ℤ) (h : m ∣ 8) (d : ℤ) (x : CH P 8) (hx : x ∈ chow P d) :
    residue m h x = 0 ↔ ∃ y ∈ chow P d, x = m • y := by
  constructor
  · rw [chow_range p] at hx
    obtain ⟨z,rfl⟩ := hx
    rw [← inCH_reduce p 8,residue_reduce,reduce_exact]
    rintro ⟨y,hy⟩
    let b := component p (level P d) y
    have hb : z = m • b := by
      have e := congrArg (component p (level P d)) hy
      rw [component_self,map_zsmul] at e
      exact e
    refine ⟨_,in_chow p d b,?_⟩
    rw [inCH_reduce,hb,map_zsmul]
  · rintro ⟨y,_,rfl⟩
    exact residue_zero m h y

include p in
theorem residue_two (d : ℤ) (x : CH P 8) (hx : x ∈ chow P d) :
    residue 2 (by decide) x = 0 ↔ ∃ y ∈ chow P d, x = (-2 : ℤ) • y := by
  rw [residue_exact p 2 (by decide) d x hx]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨-y,(chow P d).neg_mem hy,by rw [neg_zsmul,zsmul_neg,neg_neg]⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨-y,(chow P d).neg_mem hy,by rw [neg_zsmul,zsmul_neg]⟩

#print axioms chow_range
#print axioms residue_exact
#print axioms residue_two
end H4.Stacks433.B
end
