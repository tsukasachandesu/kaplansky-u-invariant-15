import H4EulerNormalize

/-!
# 五次元射影束の最初の二つの補正係数

六次元射影束で展開済みの多項式と比較する。次に、商の高次作用が偶数で
あるときの剰余を求める。四次の直交関係は C₂ の一次補正だけで使う。
-/
noncomputable section
open H4.Stacks433.EulerGeometry H4.LM
namespace H4.Stacks433.Two.Euler
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

section
variable {R : Type} [CommRing R] (a : ℕ → R) (h : a 0 = 1)

include h in
theorem five_one : secondPolynomial 5 a 1 = secondPolynomial 6 a 1 := by
  rw [raw_one a h]
  norm_num [secondPolynomial,tangentSquare,tangentTerm,firstPolynomial,Todd.t,Todd.s3,
    pairAt,evalPowers,Finset.sum_range_succ,Nat.choose,h,nsmul_eq_mul]
  ring

include h in
theorem five_two : secondPolynomial 5 a 2 = secondPolynomial 6 a 2 := by
  rw [raw_two a h]
  norm_num [secondPolynomial,tangentSquare,tangentTerm,firstPolynomial,Todd.t,Todd.s3,
    pairAt,evalPowers,Finset.sum_range_succ,Nat.choose,h,nsmul_eq_mul]
  ring

end

#print axioms five_one
#print axioms five_two

end H4.Stacks433.Two.Euler
end
