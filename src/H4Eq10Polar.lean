import H4TowerPlaneSeven

/-! # 偏極式のうち平面と指定点の基本類に残る項 -/
noncomputable section
open H4.LM H4.Work.T06 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

def weight (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then 10 else if i = 2 then 46 else if i = 3 then 128 else 0

def normal {R : Type} [Ring R] (a : R) (i : ℕ) := weight i • a ^ i

theorem normal_zero {R : Type} [Ring R] (a : R) : normal a 0 = 1 := by
  simp [normal,weight]

theorem normal_high {R : Type} [Ring R] (a : R) {i : ℕ} (h : 4 ≤ i) : normal a i = 0 := by
  have : weight i = 0 := by unfold weight; split_ifs <;> omega
  simp [normal,this]

theorem map_normal {R S : Type} [Ring R] [Ring S] (f : R →+* S) (a : R) :
    f ∘ normal a = normal (f a) := by
  funext i
  simp only [Function.comp_apply,normal,map_nsmul,map_pow]

/-- 偏極式の高次項を右因子 a⁴ にまとめる。係数環での約分は不要。 -/
private theorem eleven {R : Type} [CommRing R] (a b : R) :
    ∃ w : R, (∑ i ∈ Finset.range (11+1), (-a)^i * (b+a)^(11-i)) =
      (∑ i ∈ Finset.range 4, b^(11-i) * normal a i) + w * a^4 := by
  refine ⟨239*b^7 + 314*a*b^6 + 296*a^2*b^5 + 200*a^3*b^4 + 95*a^4*b^3 +
    30*a^5*b^2 + 6*a^6*b,?_⟩
  norm_num [Finset.sum_range_succ,normal,weight,nsmul_eq_mul]
  ring

variable {G : Type} [AddCommGroup G]

open scoped IsMulCommutative in
theorem polar_eleven (a b : AddMonoid.End G) (h : Commute a b)
    (e : G) (he : (a^4) e = 0) :
    Polar.pairing a (b+a) 11 e =
      ∑ i ∈ Finset.range 4, (b^(11-i)) (normal a i e) := by
  let u := fun _ : ℕ ↦ a
  let v := fun _ : ℕ ↦ b
  have := generated_comm u v (fun _ _ ↦ Commute.refl _) (fun _ _ ↦ h)
    (fun _ _ ↦ Commute.refl _)
  let f := (EulerGeometry.generated u v).subtype
  obtain ⟨w,hw⟩ := eleven (genLeft u v 0) (genRight u v 0)
  have eq := congrArg f hw
  simp only [map_sum,map_neg,map_add,map_mul,map_pow,normal,map_nsmul] at eq
  change Polar.pairing a (b+a) 11 =
    (∑ i ∈ Finset.range 4, b^(11-i) * normal a i) + f w * a^4 at eq
  rw [eq,AddMonoidHom.add_apply,AddMonoidHom.finsetSum_apply]
  change _ + f w ((a^4) e) = _
  rw [he,map_zero,add_zero]
  rfl

theorem polar_point (a b : AddMonoid.End G) (h : Commute a b)
    (e : G) (he : a e = 0) (n : ℕ) :
    Polar.pairing a (b+a) n e =
      ∑ i ∈ Finset.range 4, (b^(n-i)) (normal a i e) := by
  have acc (m : ℕ) : ((b+a)^m) e = (b^m) e := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ']
      change b (((b+a)^m) e) + a (((b+a)^m) e) = b ((b^m) e)
      rw [ih,show a ((b^m) e) = (b^m) (a e) from DFunLike.congr_fun (h.pow_right m).eq e,
        he,map_zero,add_zero]
  rw [Polar.pair_apply,Finset.sum_eq_single_of_mem 0 (by simp),
    Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [normal_zero,pow_zero,Nat.sub_zero]
    exact acc n
  · rintro (_|i) _ hi
    · contradiction
    rw [normal,pow_succ,AddMonoidHom.smul_apply]
    change (b^_) (_ • (a^i) (a e)) = _
    rw [he,map_zero,smul_zero,map_zero]
  · rintro (_|i) _ hi
    · contradiction
    rw [acc,pow_succ]
    change ((-a)^i) (-(a ((b^_) e))) = _
    rw [show ∀ j : ℕ, a ((b^j) e) = (b^j) (a e) from
      fun j ↦ DFunLike.congr_fun (h.pow_right j).eq e,he,map_zero,neg_zero,map_zero]

#print axioms polar_eleven
#print axioms polar_point
end H4.Stacks433.Eq10
end
