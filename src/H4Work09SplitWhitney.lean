import H4Work09SplitRead

/-!
# c₁⁸ の計算を通常の Whitney 関係だけで行う

q = 1 + c z + 2 Σ eᵢ zⁱ, u = c(U)。qu = 1 の次数 1〜8 と、
q(z)q(-z) = c(Uᗮ/U) の次数 6 だけが必要。法 8 での除算は使わない。
-/
noncomputable section
open AlgebraicGeometry H4.Generic.Cycles H4.Initial
namespace H4.Work.T09.Seed
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {W : Type*} [CommRing W] (c e2 e3 e4 e5 e6 e7 e8 : W)
    (u1 u2 u3 u4 u5 u6 : W)

section
variable
    (h8 : (8:W) = 0)
    (w1 : u1 + c = 0)
    (w2 : u2 + c*u1 + 2*e2 = 0)
    (w3 : u3 + c*u2 + 2*(e2*u1 + e3) = 0)
    (w4 : u4 + c*u3 + 2*(e2*u2 + e3*u1 + e4) = 0)
    (w5 : u5 + c*u4 + 2*(e2*u3 + e3*u2 + e4*u1 + e5) = 0)
    (w6 : u6 + c*u5 + 2*(e2*u4 + e3*u3 + e4*u2 + e5*u1 + e6) = 0)
    (w7 : c*u6 + 2*(e2*u5 + e3*u4 + e4*u3 + e5*u2 + e6*u1 + e7) = 0)
    (w8 : 2*(e2*u6 + e3*u5 + e4*u4 + e5*u3 + e6*u2 + e7*u1 + e8) = 0)
    (orth : -4*c*e5 + 8*e2*e4 - 4*e3^2 + 4*e6 = 0)

include h8 w1 w2 w3 w4 w5 w6 w7 w8 orth

theorem whitney_eight :
    c^8 = 2*(c^5*e3 + c^3*e5 + c*e7) + 4*(c^4*e4 + c^2*e6 + e8) := by
  linear_combination
    (c^7 - 14*c^5*e2 + 12*c^4*e3 + 56*c^3*e2^2 - 10*c^3*e4 - 72*c^2*e2*e3 +
      8*c^2*e5 - 56*c*e2^3 + 40*c*e2*e4 + 20*c*e3^2 - 6*c*e6 + 48*e2^2*e3 -
      16*e2*e5 - 16*e3*e4 + 4*e7) * w1 +
    (-c^6 + 12*c^4*e2 - 10*c^3*e3 - 36*c^2*e2^2 + 8*c^2*e4 + 40*c*e2*e3 -
      6*c*e5 + 16*e2^3 - 16*e2*e4 - 8*e3^2 + 4*e6) * w2 +
    (c^5 - 10*c^3*e2 + 8*c^2*e3 + 20*c*e2^2 - 6*c*e4 - 16*e2*e3 + 4*e5) * w3 +
    (-c^4 + 8*c^2*e2 - 6*c*e3 - 8*e2^2 + 4*e4) * w4 +
    (c^3 - 6*c*e2 + 4*e3) * w5 + (-c^2 + 4*e2) * w6 + c*w7 - 2*w8 +
    c^2 * orth +
    (2*c^6*e2 - 2*c^5*e3 - 10*c^4*e2^2 + c^4*e4 + 14*c^3*e2*e3 - c^3*e5 +
      16*c^2*e2^3 - 10*c^2*e2*e4 - 4*c^2*e3^2 - 21*c*e2^2*e3 + 5*c*e2*e5 +
      5*c*e3*e4 - c*e7 - 4*e2^4 + 6*e2^2*e4 + 6*e2*e3^2 - 2*e2*e6 -
      2*e3*e5 - e4^2) * h8

/-- 通常の分裂基底を与えれば、余次元 8 の残りの積の表は使わない。 -/
theorem project_eight {T : Scheme.{0}} (b : Ordinary T) (j : W →+ CH T 8)
    (p3 : j (c^5*e3) = b ⟨(5,{5}),by decide⟩)
    (p4 : j (c^4*e4) = b ⟨(4,{4}),by decide⟩)
    (p5 : j (c^3*e5) = b ⟨(3,{3}),by decide⟩)
    (p6 : j (c^2*e6) = b ⟨(2,{2}),by decide⟩)
    (p7 : j (c*e7) = b ⟨(1,{1}),by decide⟩)
    (p8 : j e8 = b (factor 0)) :
    coeff b (factor 0) (j (c^8)) = 4 := by
  rw [whitney_eight c e2 e3 e4 e5 e6 e7 e8 u1 u2 u3 u4 u5 u6 h8 w1 w2 w3 w4 w5 w6 w7 w8 orth]
  rw [show (2:W) = (↑(2:ℕ) : W) by norm_num,show (4:W) = (↑(4:ℕ) : W) by norm_num,
    ← nsmul_eq_mul,← nsmul_eq_mul]
  simp only [map_add,map_nsmul,p3,p4,p5,p6,p7,p8,coeff_basis]
  decide

end

#print axioms whitney_eight
#print axioms project_eight
end H4.Work.T09.Seed
end
