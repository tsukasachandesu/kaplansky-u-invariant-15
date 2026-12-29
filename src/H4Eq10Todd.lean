import H4Eq10Polar

/-! # 基本類に作用させた相対 Todd 類の比較 -/
noncomputable section
open H4.LM H4.LM.Todd H4.Work.T06 H4.Stacks433.EulerGeometry
open scoped IsMulCommutative
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

section
variable {R : Type} [CommRing R]

private theorem product (a b : ℕ → R) (ha : a 0 = 1) (hb : b 0 = 1) :
    t (whitneySum a b) = t a + t b ∧
    t2 (whitneySum a b) = t2 a + t a * t b + t2 b :=
  multiplicative a b ha hb (fun _ _ ↦ Commute.all _ _) (fun _ _ ↦ Commute.all _ _)
    (fun _ _ ↦ Commute.all _ _)

theorem normal_terms (h : R) (nil : h^4 = 0) :
    t (normal h) = -(4*h^3) ∧ t2 (normal h) = 0 := by
  have zero : h^6 = 0 := by rw [show (6:ℕ) = 4+2 by decide,pow_add,nil,zero_mul]
  have a : s3 (normal h) = 4*h^3 := by
    norm_num [s3,normal,weight,nsmul_eq_mul]
    ring
  have b : pairCubes (normal h) = 0 := by
    calc
      _ = -30152*h^6 := by
        norm_num [pairCubes,normal,weight,nsmul_eq_mul]
        ring
      _ = 0 := by rw [zero,mul_zero]
  unfold t t2
  rw [a,b,mul_pow,← pow_mul,show (3:ℕ)*2 = 6 by decide,zero]
  simp

/-- D は周囲の射影束、B は閉部分の射影束、Q は標的からの射影束。 -/
theorem relative_terms (D B Q : ℕ → R) (h : R) (nil : h^4 = 0)
    (d : D 0 = 1) (q : Q 0 = 1) (eq : B = whitneySum D (normal h)) :
    t (A7.relativeSeries B Q) = t (A7.relativeSeries D Q) + 4*h^3 ∧
    t2 (A7.relativeSeries B Q) = t2 (A7.relativeSeries D Q) + 4*h^3*t (A7.relativeSeries D Q) := by
  have b : B 0 = 1 := by simp [eq,whitneySum,d,normal_zero]
  have z (x : ℕ → R) : virtualSeries x x = 1 :=
    PowerSeries.mul_invOfUnit _ _ (total_constant _)
  have unit : t (A7.relativeSeries Q Q) = 0 ∧ t2 (A7.relativeSeries Q Q) = 0 := by
    simp [t,t2,s3,pairCubes,A7.relativeSeries,virtual,z,PowerSeries.coeff_one]
  have cmp := A7.differences B Q D Q b q d q
  dsimp only at cmp
  have r := product (A7.relativeSeries D Q) (A7.relativeSeries Q Q)
    (virtual_zero _ _) (virtual_zero _ _)
  have a := product B Q b q
  have c := product Q D q d
  have u := product D (normal h) d (normal_zero _)
  rw [← eq,(normal_terms h nil).1,(normal_terms h nil).2] at u
  rw [r.1,r.2,unit.1,unit.2,c.1,c.2,a.1,a.2,u.1,u.2] at cmp
  have hh : h^6 = 0 := by rw [show (6:ℕ) = 4+2 by decide,pow_add,nil,zero_mul]
  constructor
  · linear_combination cmp.1
  · rw [t_relative_comm _ _ d q]
    linear_combination cmp.2 + 16 * hh

end
end H4.Stacks433.Eq10
end
