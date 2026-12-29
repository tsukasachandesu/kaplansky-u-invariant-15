import H4EulerOrderedRecords

/-! # 点で検出される二つの特性数

重み 3 では v 倍、重み 6 では v² 倍の寄与が自動で消える。
後者で残る v 倍は三次元の特性数である。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM hiding Z
open H4.LM.Truncated
open H4.Work.T09.GrNumbers.Ordered
open scoped Classical
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Lines
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000
variable {n : ℕ} {d : ℤ} {p u w : Coeff}
open H4.Work.T09 (row)
open H4.Work.T09.GrNumbers H4.LM.Corrected
open H4.Work.T09.Seed (seedGroup)

abbrev Variety := Source (spaces 0).p

def number₃ (W : Variety) : ZMod 8 := coeff 0 [] ((moduleAt 0).gen W).2.1
def number₆ (W : Variety) : ZMod 8 := coeff 0 [] ((moduleAt 0).gen W).2.2

theorem dim_at_point (W : Variety) : codim W = -(W.dim : ℤ) := by
  rw [Corrected.codim,(spaces 0).dim]; simp

theorem point_gen (W : Variety) : (moduleAt 0).gen W ∈ (moduleAt 0).M (-↑W.dim) :=
  Submodule.subset_span ⟨W,0,by decide,by rw [dim_at_point]; simp,by simp⟩

theorem detect {x : Carrier (spaces 0).Y} (hx : x ∈ (moduleAt 0).M d)
    (f : Carrier (spaces 0).Y →+ ZMod 8) (h : f x ≠ 0) :
    ∃ (W : Variety) (i : ℕ), i < 3 ∧ -(W.dim : ℤ) = d + 3*i ∧
      f ((timesV _ ^ i) ((moduleAt 0).gen W)) ≠ 0 := by
  by_contra! none
  apply h
  clear h
  unfold Corrected.M at hx
  induction hx using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨W,i,hi,hW,rfl⟩ := e
    exact none W i hi ((dim_at_point _).symm.trans hW)
  | zero => exact map_zero _
  | add x y _ _ h g => rw [map_add,h,g,zero_add]
  | smul r x _ h =>
    rw [← ZMod.natCast_zmod_val r,Nat.cast_smul_eq_nsmul,map_nsmul,h,smul_zero]


def Fails₃ : Prop := ∃ W : Variety, W.dim = 3 ∧ 4 * number₃ W ≠ 0
def Fails₆ : Prop := ∃ W : Variety, W.dim = 6 ∧ 2 * number₆ W ≠ 0

variable {a b c : ℤ}

theorem PointValue.detect₃ (v : PointValue (-3) a b c) (bad : ¬ 2 ∣ b) : Fails₃ := by
  obtain ⟨x,hx,_,e,_⟩ := v
  let f : Carrier (spaces 0).Y →+ ZMod 8 := (4 : ℕ) • (coeff 0 []).comp
    ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
  have h : f x ≠ 0 := by
    change (4 : ℕ) • coeff 0 [] x.2.1 ≠ 0
    rw [e,nsmul_eq_mul,show (↑(4:ℕ) : ZMod 8) = ↑(4:ℤ) by decide,← Int.cast_mul,
      Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat]
    omega
  obtain ⟨W,i,hi,g,hW⟩ := detect hx f h
  interval_cases i
  · exact ⟨W,by omega,by simpa [number₃,f,nsmul_eq_mul] using hW⟩
  · exfalso
    apply hW
    change (4 : ℕ) • coeff 0 [] ((-2:ℤ) • ((moduleAt 0).gen W).1) = 0
    rw [map_zsmul,nsmul_eq_mul,zsmul_eq_mul,← mul_assoc,
      show (↑(4:ℕ) : ZMod 8) * ↑(-2:ℤ) = 0 by decide,zero_mul]
  · omega

#print axioms PointValue.detect₃


theorem PointValue.detect₆ (v : PointValue (-6) a b c) (bad : ¬ 4 ∣ c) :
    Fails₃ ∨ Fails₆ := by
  obtain ⟨x,hx,_,_,e⟩ := v
  let f : Carrier (spaces 0).Y →+ ZMod 8 := (2 : ℕ) • (coeff 0 []).comp
    ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))
  have h : f x ≠ 0 := by
    change (2 : ℕ) • coeff 0 [] x.2.2 ≠ 0
    rw [e,nsmul_eq_mul,show (↑(2:ℕ) : ZMod 8) = ↑(2:ℤ) by decide,← Int.cast_mul,
      Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat]
    omega
  obtain ⟨W,i,hi,g,hW⟩ := detect hx f h
  interval_cases i
  · exact Or.inr ⟨W,by omega,by simpa [number₆,f,nsmul_eq_mul] using hW⟩
  · refine Or.inl ⟨W,by omega,?_⟩
    change (2 : ℕ) • coeff 0 [] ((-2:ℤ) • ((moduleAt 0).gen W).2.1) ≠ 0 at hW
    rw [map_zsmul,nsmul_eq_mul,zsmul_eq_mul,← mul_assoc,
      show (↑(2:ℕ) : ZMod 8) * ↑(-2:ℤ) = 4 by decide] at hW
    exact hW
  · exfalso
    apply hW
    rw [sq,Module.End.mul_apply,square]
    change (2 : ℕ) • coeff 0 [] ((4:ℤ) • ((moduleAt 0).gen W).1) = 0
    rw [map_zsmul,nsmul_eq_mul,zsmul_eq_mul,← mul_assoc,
      show (↑(2:ℕ) : ZMod 8) * ↑(4:ℤ) = 0 by decide,zero_mul]

#print axioms PointValue.detect₆

end H4.Stacks433.EulerGeometry.Lines
end
