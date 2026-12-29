import H4A7Todd

/-! # 仮想束とひねりの三次 Newton 和 -/
noncomputable section
open H4.LM H4.Work.T06
open scoped IsMulCommutative
namespace H4.Stacks433.EulerGeometry
set_option maxHeartbeats 1100000

/- ## 可換な作用素族の三次 Newton 和
-/
section
section
variable {R : Type} [CommRing R]

theorem t_product (a b : ℕ → R) (ha : a 0 = 1) (hb : b 0 = 1) :
    Todd.t (whitneySum a b) = Todd.t a + Todd.t b :=
  (multiplicative a b ha hb (fun _ _ => Commute.all _ _) (fun _ _ => Commute.all _ _)
    (fun _ _ => Commute.all _ _)).1

/-- A7 の差の公式を、二つの因子がともに底のときに使う。 -/
theorem t_relative_comm (a b : ℕ → R) (ha : a 0 = 1) (hb : b 0 = 1) :
    Todd.t (A7.relativeSeries a b) = Todd.t b - Todd.t a := by
  have unit (w : ℕ → R) : Todd.t (Todd.virtual w w) = 0 := by
    have e : Todd.virtualSeries w w = 1 :=
      PowerSeries.mul_invOfUnit _ _ (Todd.total_constant w)
    simp [Todd.t,Todd.s3,Todd.virtual,e,PowerSeries.coeff_one]
  have z : Todd.t (A7.relativeSeries b b) = 0 := unit _
  have h := (A7.differences a b b b ha hb hb hb).1
  have u : A7.relativeSeries b b 0 = 1 := Todd.virtual_zero _ _
  rw [t_product _ _ u u,z,add_zero,sub_zero,t_product _ _ hb hb,t_product _ _ ha hb] at h
  rw [h,add_sub_add_right_eq_sub]

end

section
variable {R : Type} [Ring R]

def generated (a b : ℕ → R) := Subring.closure (Set.range a ∪ Set.range b)

theorem generated_comm (a b : ℕ → R)
    (aa : ∀ i j, Commute (a i) (a j)) (ab : ∀ i j, Commute (a i) (b j))
    (bb : ∀ i j, Commute (b i) (b j)) : IsMulCommutative (generated a b) := by
  apply Subring.isMulCommutative_closure
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩) _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
  · exact aa _ _
  · exact ab _ _
  · exact (ab _ _).symm
  · exact bb _ _

def genLeft (a b : ℕ → R) (i : ℕ) : generated a b :=
  ⟨a i,Subring.subset_closure (Or.inl ⟨i,rfl⟩)⟩

def genRight (a b : ℕ → R) (i : ℕ) : generated a b :=
  ⟨b i,Subring.subset_closure (Or.inr ⟨i,rfl⟩)⟩

theorem t_relative (a b : ℕ → R) (ha : a 0 = 1) (hb : b 0 = 1)
    (aa : ∀ i j, Commute (a i) (a j)) (ab : ∀ i j, Commute (a i) (b j))
    (bb : ∀ i j, Commute (b i) (b j)) :
    Todd.t (A7.relativeSeries a b) = Todd.t b - Todd.t a := by
  have := generated_comm a b aa ab bb
  let f := (generated a b).subtype
  have h := congrArg f (t_relative_comm (genLeft a b) (genRight a b)
    (Subtype.ext ha) (Subtype.ext hb))
  rw [map_sub,Todd.map_t,Todd.map_t,Todd.map_t] at h
  change Todd.t (f ∘ A7.relativeSeries _ _) = _ at h
  rw [A7.map_relative] at h
  exact h

end

end

/- ## ひねりの三次 Newton 和

相対次元を変数のまま扱い、Pascal の公式で二項係数を消す。
2 や 3 が可逆である必要はない。
-/
section
variable {R : Type} [Ring R]

def twisted (r : ℕ) (h : R) (a : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n+1), (r+n).choose (n-i) • ((-h)^(n-i) * a i)

section
variable {S : Type} [CommRing S]

private theorem cubic (x h a b c A B C : S)
    (e : 2*A = x*(x+1)) (f : B = A + (x+1)) (g : 3*C = x*B) :
    (a-x*h)^3 - 3*(a-x*h)*(b-(x+1)*h*a+A*h^2) +
      3*(c-(x+2)*h*b+B*h^2*a-C*h^3) =
    (a^3-3*a*b+3*c) - x*h^3 + 3*h^2*a + 3*h*a^2 - 6*h*b := by
  calc
    _ = (a^3-3*a*b+3*c) - x*h^3 + 3*h^2*a + 3*h*a^2 - 6*h*b +
        (2*A-x*(x+1)) * (x*h^3) +
        (B-(A+(x+1))) * (3*h^2*a-x*h^3) - (3*C-x*B) * h^3 := by ring
    _ = _ := by rw [e,g,f]; ring

theorem twisted_cubic_comm (r : ℕ) (h : S) (a : ℕ → S) (ha : a 0 = 1) :
    -Todd.t (twisted r h a) =
      -Todd.t a - ↑(r+1)*h^3 + 3*h^2*a 1 + 3*h*a 1^2 - 6*h*a 2 := by
  have e : 2 * (r+2).choose 2 = (r+1)*(r+1+1) := by
    have p := Nat.choose_succ_right_eq (r+2) 1
    rw [Nat.choose_one_right,show r+2-1 = r+1 by omega,mul_comm] at p
    exact p.trans (mul_comm _ _)
  have f : (r+3).choose 2 = (r+2).choose 2 + (r+1+1) := by
    rw [Nat.choose_succ_succ (r+2) 1,Nat.choose_one_right,add_comm]
  have g : 3 * (r+3).choose 3 = (r+1)*(r+3).choose 2 := by
    have p := Nat.choose_succ_right_eq (r+3) 2
    rw [show r+3-2 = r+1 by omega,mul_comm] at p
    exact p.trans (mul_comm _ _)
  have eq := cubic ((r+1 : ℕ) : S) h (a 1) (a 2) (a 3) ((r+2).choose 2)
    ((r+3).choose 2) ((r+3).choose 3) (by exact_mod_cast congrArg (Nat.cast : ℕ → S) e) (by exact_mod_cast congrArg (Nat.cast : ℕ → S) f)
      (by exact_mod_cast congrArg (Nat.cast : ℕ → S) g)
  simp only [Todd.t,Todd.s3,neg_neg,twisted,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.reduceSub,Nat.choose_zero_right,Nat.choose_one_right,ha,nsmul_eq_mul]
  push_cast at eq ⊢
  convert eq using 1; ring

end

theorem map_twisted {S : Type} [Ring S] (φ : R →+* S) (r : ℕ) (h : R) (a : ℕ → R) :
    (fun n => φ (twisted r h a n)) = twisted r (φ h) (fun i => φ (a i)) := by
  funext n
  simp only [twisted,map_sum,map_nsmul,map_mul,map_pow,map_neg]

theorem twisted_cubic (r : ℕ) (h : R) (a : ℕ → R) (ha : a 0 = 1)
    (ah : ∀ i, Commute h (a i)) (aa : ∀ i j, Commute (a i) (a j)) :
    -Todd.t (twisted r h a) =
      -Todd.t a - ↑(r+1)*h^3 + 3*h^2*a 1 + 3*h*a 1^2 - 6*h*a 2 := by
  let b : ℕ → R := fun _ => h
  have := generated_comm b a (fun _ _ => Commute.refl _) (fun _ i => ah i) aa
  let φ := (generated b a).subtype
  have e := congrArg φ (twisted_cubic_comm r (genLeft b a 0) (genRight b a) (Subtype.ext ha))
  simp only [map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat,map_natCast,Todd.map_t,map_twisted] at e
  exact e

end

#print axioms twisted_cubic

end H4.Stacks433.EulerGeometry
