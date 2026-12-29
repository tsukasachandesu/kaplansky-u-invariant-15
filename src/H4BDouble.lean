import H4BOrdinary

/-! # B1　一次項から二次項に現れる係数 −2 を法 2 から法 4 に移す -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

variable {P : Scheme.{0}}

private theorem scale_zero (a : CH P 4) : (-2 : ℤ) • ((2 : ℤ) • a) = 0 := by
  rw [neg_zsmul,← mul_smul,show (2 : ℤ) * 2 = 4 by decide,multiple_zero,neg_zero]

/-- 法 2 の代表元の −2 倍を法 4 で読む。2 捩れの不存在を仮定しない。 -/
def double : CH P 2 →+ CH P 4 :=
  QuotientAddGroup.lift (relations P 2) ((-2 : ℤ) • (cl 4 : Cycles.Cycle P →+ CH P 4)) (by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change (-2 : ℤ) • cl 4 z = 0
    rcases hz with hp | ⟨y,rfl⟩
    · rw [cl_principal 4 hp,smul_zero]
    · rw [map_zsmul,scale_zero])

theorem double_prime (x : P) :
    double (prime 2 x) = (-2 : ℤ) • prime 4 x := rfl

theorem double_residue (a : CH P 8) :
    double (residue 2 (by decide) a) = (-2 : ℤ) • residue 4 (by decide) a := by
  have e : double.comp (residue (P := P) 2 (by decide)) =
      (-2 : ℤ) • residue 4 (by decide) := by
    apply ext_prime
    intro x
    change double (residue 2 (by decide) (prime 8 x)) =
      (-2 : ℤ) • residue 4 (by decide) (prime 8 x)
    rw [residue_prime,residue_prime,double_prime]
  exact DFunLike.congr_fun e a

#print axioms double_residue
end H4.Stacks433.B
end
