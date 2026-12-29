import H4SeedModule

/-!
# 分裂後の積は周囲の Chow 環で計算する

Cᵢ Cⱼ が持ち上げの張る部分加群に属するという仮定を置かない。
v を掛けてから周囲の環で零になることを使う。
-/
noncomputable section
namespace H4.Initial.Incidence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable (u : Incidence)

def chernClass (i : ℕ) : u.A := u.corr (u.Q.H ^ (5+i))

theorem expansion (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 8) :
    u.chernClass i = 2 * u.corr (u.Q.plane (8-i)) +
      u.A.v * (if i ≤ 5 then u.corr (u.Q.plane (8-i-3)) else 0) := by
  by_cases h : i ≤ 5
  · have e := u.Q.section_formula (8-i) (by omega) (by omega)
    rw [show 13 - (8-i) = 5+i by omega] at e
    rw [if_pos h,chernClass,e,map_add,map_add,u.corr_v,two_mul]
  · have e := u.Q.section_short (8-i) (by omega) (by omega)
    rw [show 13 - (8-i) = 5+i by omega] at e
    rw [if_neg h,chernClass,e,map_add,mul_zero,add_zero,two_mul]

theorem kill_one (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 8) :
    u.A.v ^ 2 * u.chernClass i = 0 := by
  have h (x y : u.A) : u.A.v ^ 2 * (2*x+u.A.v*y) = 0 := by
    linear_combination x*u.A.twice + y*u.A.nil
  rw [u.expansion i lo hi,h]

theorem kill_two (i j : ℕ) (li : 2 ≤ i) (lj : 2 ≤ j) (hi : i ≤ 8) (hj : j ≤ 8) :
    u.A.v * (u.chernClass i * u.chernClass j) = 0 := by
  have h (x y z t : u.A) : u.A.v * ((2*x+u.A.v*y) * (2*z+u.A.v*t)) = 0 := by
    linear_combination x*z*u.A.four + (x*t+y*z)*u.A.twice + y*t*u.A.nil
  rw [u.expansion i li hi,u.expansion j lj hj,h]

/-- 分裂後の積を高次因子の個数で分類する。 -/
def Shape (n : ℕ) (x : u.A) : Prop :=
  x = u.first^n ∨
  (∃ i k, 2 ≤ i ∧ k+i = n ∧ x = u.first^k * u.chernClass i) ∨
  (∃ i j, 2 ≤ i ∧ 2 ≤ j ∧ i+j ≤ n ∧ ∃ y, x = u.chernClass i * u.chernClass j * y)

theorem next_shape {n : ℕ} {x : u.A} (w : u.Shape n x) (i : ℕ) (hi : 0 < i) :
    u.Shape (n+i) (u.chernClass i * x) := by
  by_cases e : i = 1
  · subst i
    change u.Shape (n+1) (u.first * x)
    rcases w with rfl | ⟨i,k,h,eq,rfl⟩ | ⟨i,j,li,lj,h,y,rfl⟩
    · exact Or.inl (pow_succ' _ _).symm
    · exact Or.inr (Or.inl ⟨i,k+1,h,by omega,by rw [pow_succ',mul_assoc]⟩)
    · exact Or.inr (Or.inr ⟨i,j,li,lj,by omega,u.first*y,by ring⟩)
  · have lo : 2 ≤ i := by omega
    rcases w with rfl | ⟨j,k,h,eq,rfl⟩ | ⟨j,l,lj,ll,h,y,rfl⟩
    · exact Or.inr (Or.inl ⟨i,n,lo,rfl,mul_comm _ _⟩)
    · exact Or.inr (Or.inr ⟨i,j,lo,h,by omega,u.first^k,by ring⟩)
    · exact Or.inr (Or.inr ⟨j,l,lj,ll,by omega,u.chernClass i*y,by ring⟩)

namespace ModuleFrame
variable {u} (d : u.ModuleFrame)

/-- 2 Eᵢ + v Eᵢ₊₃ の係数は、k = 0 で 2+v、それ以外で零。 -/
theorem one_factor (i k : ℕ) (lo : 2 ≤ i) (hi : i ≤ 5) (hk : k ≤ 5) :
    u.first ^ k * u.chernClass i ∈ d.good := by
  obtain ⟨x,hx,sx⟩ := d.mixed k hk ⟨8-i,by omega⟩
  obtain ⟨y,hy,sy⟩ := d.mixed k hk ⟨8-i-3,by omega⟩
  have val : (x + x + R.v • y : d.M).val = u.first ^ k * u.chernClass i := by
    change x.val + x.val + u.A.v * y.val = _
    rw [hx,hy,u.expansion i lo (by omega),if_pos hi,two_mul]
    ring
  rw [← val,d.good_iff,map_add d.single,map_add d.single,map_smul,smul_eq_mul,sx,sy]
  split
  · rw [mul_one,one_add_one_eq_two,R.killed_C₂]
  · simp

theorem two {x : u.A} (w : u.Shape 2 x) : x ∈ d.good := by
  rcases w with rfl | ⟨i,k,lo,h,rfl⟩ | ⟨i,j,hi,hj,h,_⟩
  · exact d.pure _ (by decide)
  · exact d.one_factor i k lo (by omega) (by omega)
  · omega

theorem five {x : u.A} (w : u.Shape 5 x) : u.A.v * x ∈ d.good := by
  rcases w with rfl | ⟨i,k,lo,h,rfl⟩ | ⟨i,j,hi,hj,h,y,rfl⟩
  · exact d.v_mem (d.pure _ (by decide))
  · exact d.v_mem (d.one_factor i k lo (by omega) (by omega))
  · rw [← mul_assoc,u.kill_two i j hi hj (by omega) (by omega),zero_mul]
    exact d.good.zero_mem

#print axioms two
#print axioms five
end ModuleFrame
end H4.Initial.Incidence
end
