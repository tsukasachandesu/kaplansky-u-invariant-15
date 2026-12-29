import H4A7Series

/-! # A7　補正順像には二つの特性類の比較で足りる -/
noncomputable section
open PowerSeries H4.LM.Todd H4.Work.T06
namespace H4.Stacks433.A7
set_option maxHeartbeats 1300000

section
variable {R : Type} [CommRing R]

private theorem mul_terms (a b : ℕ → R) (ha : a 0 = 1) (hb : b 0 = 1) :
    t (whitneySum a b) = t a + t b ∧
    t2 (whitneySum a b) = t2 a + t a * t b + t2 b :=
  multiplicative a b ha hb (fun _ _ => Commute.all _ _) (fun _ _ => Commute.all _ _)
    (fun _ _ => Commute.all _ _)

private theorem div_terms (a b : ℕ → R) (hb : b 0 = 1) :
    t (virtual a b) = t a - t b ∧
    t2 (virtual a b) = t2 a - t2 b - (t a - t b) * t b := by
  have h (i : ℕ) (hi : 1 ≤ i) (ht : i ≤ 6) : whitneySum (virtual a b) b i = a i := by
    have e := congrArg (coeff i) (H4.LM.Todd.whitney a b)
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    have v (j : ℕ) (hj : j ≤ 6) : coeff j (totalSix b) = b j := by
      rw [totalSix,coeff_mk,if_pos hj]
      split
      · subst j; exact hb.symm
      · rfl
    have z : coeff i (totalSix a) = a i := by
      rw [totalSix,coeff_mk,if_neg (by omega),if_pos ht]
    refine Eq.trans ?_ (e.trans z)
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [v _ (by omega)]
    rfl
  obtain ⟨l,q⟩ := mul_terms (virtual a b) b (virtual_zero _ _) hb
  have f : t (whitneySum (virtual a b) b) = t a := by
    unfold t s3
    rw [h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide)]
  have g : t2 (whitneySum (virtual a b) b) = t2 a := by
    unfold t2 s3 pairCubes
    rw [h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide),
      h 4 (by decide) (by decide),h 5 (by decide) (by decide),h 6 (by decide) (by decide)]
  rw [f] at l
  rw [g] at q
  constructor
  · rw [l,add_sub_cancel_right]
  · rw [l,q]; ring

private theorem rel_terms (a b : ℕ → R) (ha : a 0 = 1) (hb : b 0 = 1) :
    t (relativeSeries a b) = t b - t a ∧
    t2 (relativeSeries a b) = t2 b - t2 a - (t b - t a) * t a := by
  have v : t (fun _ => (0 : R)) = 0 := by simp [t,s3]
  have w : t2 (fun _ => (0 : R)) = 0 := by simp [t2,s3,pairCubes]
  obtain ⟨fa,ga⟩ := div_terms (fun _ => 0) a ha
  obtain ⟨fb,gb⟩ := div_terms (fun _ => 0) b hb
  obtain ⟨f,g⟩ := div_terms (virtual (fun _ => 0) a) (virtual (fun _ => 0) b) (virtual_zero _ _)
  unfold relativeSeries
  rw [f,g,fa,fb,ga,gb,v,w]
  constructor <;> ring

/-- 一次の差が零なら、二次の差は分母を払っても変わらない。
係数 2 や 3 を逆にする必要はない。 -/
theorem differences (x b u v : ℕ → R) (hx : x 0 = 1) (hb : b 0 = 1)
    (hu : u 0 = 1) (hv : v 0 = 1) :
    let l := relativeSeries x b
    let r := whitneySum (relativeSeries u b) (relativeSeries v b)
    let a := whitneySum x b
    let d := whitneySum v u
    t l - t r = t d - t a ∧
    t2 l - t2 r = t2 d - t2 a + (t b - t x - t u - t v) * (t d - t a) := by
  obtain ⟨fx,gx⟩ := rel_terms x b hx hb
  obtain ⟨fu,gu⟩ := rel_terms u b hu hb
  obtain ⟨fv,gv⟩ := rel_terms v b hv hb
  obtain ⟨fa,ga⟩ := mul_terms x b hx hb
  obtain ⟨fd,gd⟩ := mul_terms v u hv hu
  obtain ⟨fr,gr⟩ := mul_terms (relativeSeries u b) (relativeSeries v b)
    (virtual_zero _ _) (virtual_zero _ _)
  dsimp only
  rw [fx,gx,fr,gr,fa,ga,fd,gd,fu,gu,fv,gv]
  constructor <;> ring

end

section
variable {R S : Type} [Ring R] [Ring S] (f : R →+* S) (a b : ℕ → R)

theorem map_sum_terms : f ∘ whitneySum a b = whitneySum (f ∘ a) (f ∘ b) := by
  funext i
  simp only [Function.comp_apply,whitneySum,map_sum,map_mul]

theorem map_relative : f ∘ relativeSeries a b = relativeSeries (f ∘ a) (f ∘ b) := by
  have e (w : ℕ → R) : f ∘ virtual (fun _ => 0) w = virtual (fun _ => 0) (f ∘ w) := by
    funext i
    rw [Function.comp_apply,map_virtual]
    simp only [Function.comp_def,map_zero]
  funext i
  rw [Function.comp_apply,relativeSeries,map_virtual,e,e]
  rfl

end
#print axioms differences
end H4.Stacks433.A7
end
