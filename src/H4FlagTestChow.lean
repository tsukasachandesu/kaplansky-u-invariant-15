import H4Cycles
import Mathlib.Data.ZMod.Basic

/-!
# 試験族の基底の一般点係数と、整数値の写像の法 8 への還元

動かした旗から基底へ押した後に genericCoeff を取る。
整数の行変換が終わった後にだけ modEight を使う。通常の基底は使わない。
-/
noncomputable section
open AlgebraicGeometry TopologicalSpace H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.FlagTests

variable {X Y : Scheme.{0}}

/-- 全次数を含む Chow 群からでも余次元零の係数だけを取れる。 -/
def genericCoeff (S : Scheme.{0}) [IsIntegral S] : CH S 0 →+ ℤ :=
  QuotientAddGroup.lift (relations S 0) (Finsupp.applyAddHom (genericPoint S)) (by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change z (genericPoint S) = 0
    rcases hz with hp | ⟨w,rfl⟩
    · exact Curve.principal_generic hp
    · simp)

@[simp] theorem genericCoeff_prime (S : Scheme.{0}) [IsIntegral S] :
    genericCoeff S (prime 0 (genericPoint S)) = 1 := by
  change (Finsupp.single (genericPoint S) (1 : ℤ)) (genericPoint S) = 1
  exact Finsupp.single_eq_same

/-- 整数値の加法写像は、主因子および 8 倍を法 8 で消す。 -/
def modEight (D : CH X 0 →+ ℤ) : CH X 8 →+ ZMod 8 :=
  QuotientAddGroup.lift (relations X 8)
    ((Int.castRingHom (ZMod 8)).toAddMonoidHom.comp (D.comp (cl 0))) (by
      apply (AddSubgroup.closure_le _).mpr
      intro z hz
      change (↑(D (cl 0 z)) : ZMod 8) = 0
      rcases hz with hp | ⟨w,rfl⟩
      · rw [cl_principal _ hp, map_zero, Int.cast_zero]
      · rw [map_zsmul, map_zsmul, zsmul_eq_mul, Int.cast_mul]
        simp [show (8 : ZMod 8) = 0 by decide])

@[simp] theorem modEight_reduce (D : CH X 0 →+ ℤ) (x : CH X 0) :
    modEight D (reduce 8 x) = ↑(D x) := by
  obtain ⟨z,rfl⟩ := cl_surj 0 x
  rfl

theorem modEight_map (D : CH X 0 →+ ℤ) (E : CH Y 0 →+ ℤ)
    (r : CH X 0 →+ CH Y 0) (s : CH X 8 →+ CH Y 8)
    (sq : ∀ x, s (reduce 8 x) = reduce 8 (r x)) (eq : E.comp r = D) (y : CH X 8) :
    modEight E (s y) = modEight D y := by
  obtain ⟨x,rfl⟩ := reduce_surjective 8 y
  rw [sq, modEight_reduce, modEight_reduce, ← eq]
  rfl

#print axioms genericCoeff_prime
#print axioms modEight_reduce
#print axioms modEight_map
end H4.FlagTests
end
