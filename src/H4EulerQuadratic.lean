import H4EulerFormula

/-!
# 射影束の二次補正と相対項

二つの射影の比較はすべての次数で成立する。一次と同じ積公式を
A7 の差の式に代入すると、二次項は底の項、一次の積と相対項に分かれる。
-/
noncomputable section
open H4.LM H4.Work.T06
open scoped IsMulCommutative
namespace H4.Stacks433.EulerGeometry
set_option maxHeartbeats 1700000

theorem relative_self {R : Type} [Ring R] (b : ℕ → R) :
    Todd.t (A7.relativeSeries b b) = 0 ∧ Todd.t2 (A7.relativeSeries b b) = 0 := by
  have ht (w : ℕ → R) :
      Todd.t (Todd.virtual w w) = 0 ∧ Todd.t2 (Todd.virtual w w) = 0 := by
    have z : Todd.virtualSeries w w = 1 :=
      PowerSeries.mul_invOfUnit _ _ (Todd.total_constant w)
    simp [Todd.t,Todd.t2,Todd.pairCubes,Todd.s3,Todd.virtual,z,PowerSeries.coeff_one]
  exact ht _

section
variable {R : Type} [CommRing R]

private theorem product2 (a b : ℕ → R) (ha : a 0 = 1) (hb : b 0 = 1) :
    Todd.t2 (whitneySum a b) = Todd.t2 a + Todd.t a * Todd.t b + Todd.t2 b :=
  (multiplicative a b ha hb (fun _ _ => Commute.all _ _) (fun _ _ => Commute.all _ _)
    (fun _ _ => Commute.all _ _)).2

theorem relative_pair (a s b : ℕ → R) (ha : a 0 = 1) (hs : s 0 = 1) (hb : b 0 = 1) :
    Todd.t2 (A7.relativeSeries (whitneySum a s) b) =
      Todd.t2 (A7.relativeSeries a b) + Todd.t (A7.relativeSeries a b) * (-Todd.t s) +
      (4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s) := by
  have hx : whitneySum a s 0 = 1 := by simp [whitneySum,ha,hs]
  have unit := relative_self b
  have g := (A7.differences (whitneySum a s) b a b hx hb ha hb).2
  have z (c : ℕ → R) : A7.relativeSeries c b 0 = 1 := Todd.virtual_zero _ _
  rw [product2 _ _ (z a) (z b),unit.1,unit.2,mul_zero,add_zero,add_zero,product2 _ _ hb ha,
    product2 _ _ hx hb,product2 _ _ ha hs,t_product _ _ hb ha,t_product _ _ hx hb,
    t_product _ _ ha hs] at g
  rw [sub_eq_iff_eq_add.mp g,t_relative_comm _ _ ha hb]
  have q : Todd.t2 s = 7 * Todd.pairCubes s - 3 * Todd.t s ^ 2 := by
    rw [Todd.t2,Todd.t,neg_sq]
  rw [q]
  ring

end

section
variable {R : Type} [Ring R] (U : Subring R) [IsMulCommutative U]

private theorem map_cubes (a : ℕ → U) :
    U.subtype (Todd.pairCubes a) = Todd.pairCubes (U.subtype ∘ a) := by
  simp only [Todd.pairCubes,map_add,map_sub,map_mul,map_pow,map_ofNat,Function.comp_apply]

theorem relative_pair_in (a s b : ℕ → R) (ha : a 0 = 1) (hs : s 0 = 1) (hb : b 0 = 1)
    (ma : ∀ i, a i ∈ U) (ms : ∀ i, s i ∈ U) (mb : ∀ i, b i ∈ U) :
    Todd.t2 (A7.relativeSeries (whitneySum a s) b) =
      Todd.t2 (A7.relativeSeries a b) + Todd.t (A7.relativeSeries a b) * (-Todd.t s) +
      (4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s) := by
  let x : ℕ → U := fun i => ⟨a i,ma i⟩
  let y : ℕ → U := fun i => ⟨s i,ms i⟩
  let z : ℕ → U := fun i => ⟨b i,mb i⟩
  have e := congrArg U.subtype
    (relative_pair x y z (Subtype.ext ha) (Subtype.ext hs) (Subtype.ext hb))
  have rel (f g : ℕ → U) : (fun n => U.subtype (A7.relativeSeries f g n)) =
      A7.relativeSeries (U.subtype ∘ f) (U.subtype ∘ g) := A7.map_relative _ _ _
  simp only [Todd.map_t,Todd.map_t2,map_add,map_mul,map_neg,map_sub,map_pow,
    map_ofNat,map_cubes,rel,A7.map_sum_terms] at e
  exact e

theorem vertical_second (t s : ℕ → R) (ht : t 0 = 1) (hs : s 0 = 1)
    (mt : ∀ i, t i ∈ U) (ms : ∀ i, s i ∈ U) :
    Todd.t2 (A7.relativeSeries (whitneySum t s) t) = 4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s := by
  have z := relative_self t
  rw [relative_pair_in U t s t ht hs ht mt ms mt,z.1,z.2,zero_mul,zero_add,zero_add]

end

end H4.Stacks433.EulerGeometry
