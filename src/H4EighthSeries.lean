import H4Work05Lower

/-! # 射影閉包の順像を全次数で読む
正の超平面冪はアフィン部分に制限すると消える。六つの境界切断から
得た左逆を使うと、七次以降も同じ逆級数の係数であることが従う。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.LM PowerSeries
open Compactification (closure projective affine)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {i : I} {a : Level i.val} {z : StageOver a} {hi : i.val < 6}
    (d : Data (i:=i) z hi)

private theorem mul_eval {A : Type*} [AddCommGroup A] (f g : AddMonoid.End A) (x : A) :
    (f * g) x = f (g x) := rfl

private theorem Data.read_power
    (hz : ∀ v, openChow (affine z) 0 (d.H v) = 0) (n : ℕ) (x : CH z.Y 0) :
    Infinity.evaluate d.L d.H d.push ((d.H ^ n) (d.L x)) = if n = 0 then x else 0 := by
  cases n with
  | zero => exact Infinity.evaluate_power _ _ _ d.norm 0 (by decide) x
  | succ n =>
    obtain ⟨r,_,back⟩ := d.back
    rw [← back, pow_succ', mul_eval, hz, map_zero, if_neg (Nat.succ_ne_zero _)]

private theorem recover {R : Type*} [Ring R] (a b : PowerSeries R) (c : constantCoeff a = 1)
    (p : a * b = 1) : a.invOfUnit 1 = b := by
  rw [← mul_one (a.invOfUnit 1),← p,← mul_assoc,invOfUnit_mul _ _ c,one_mul]

private theorem full_inverse {X : Scheme.{0}} (u : Op X) (s : ℕ → AddMonoid.End (CH X 0))
    (h : Diagonal.totalSix u * PowerSeries.mk (R:=AddMonoid.End (CH X 0)) s = 1) :
    quotientChern u = s := by
  have e := recover (R:=AddMonoid.End (CH X 0)) (Diagonal.totalSix u) _ (constant_six u) h
  funext n
  rw [quotientChern,e,coeff_mk]

theorem Data.full_series
    (hz : ∀ v, openChow (affine z) 0 (d.H v) = 0) :
    quotientChern (Moments.chern d.S) = d.S := by
  let u : Op z.Y := Moments.chern d.S
  have prod : Diagonal.totalSix u * PowerSeries.mk (R:=AddMonoid.End (CH z.Y 0)) d.S = 1 := by
    ext n x
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one]
    let ev : AddMonoid.End (CH z.Y 0) →+ CH z.Y 0 :=
      AddMonoidHom.mk' (fun f => f x) (by intros; rfl)
    change ev _ = ev _
    rw [map_sum]
    simp only [Diagonal.totalSix, coeff_mk, show ∀ f, ev f = f x from fun _ => rfl,
      mul_eval]
    let v := fun j : ℕ => rankSix u j (d.S (n-j) x)
    let w := fun j : ℕ => Moments.chern d.S j (d.push ((d.H ^ (6-j)) ((d.H ^ n) (d.L x))))
    have eq : ∑ j ∈ Finset.range (n+1), v j = ∑ j ∈ Finset.range 7, w j := by
      have v0 (j : ℕ) (hj : 6 < j) : v j = 0 := by
        simp [v,rankSix,show j ≠ 0 by omega,not_le.mpr hj]
      have w0 (j : ℕ) (hj : j ≤ 6) (hn : n < j) : w j = 0 := by
        unfold w
        rw [← mul_eval, ← pow_add, d.norm _ (by omega), if_neg (by omega), map_zero]
      have same (j : ℕ) (hj : j ≤ 6) (hn : j ≤ n) : v j = w j := by
        have e : rankSix u j = Moments.chern d.S j := by
          by_cases hj0 : j = 0
          · subst j
            rw [Moments.chern,Todd.virtual_zero]
            rfl
          · rw [rankSix,if_neg hj0,if_pos hj]
        unfold v w
        rw [e,← mul_eval (d.H ^ (6-j)) (d.H ^ n),← pow_add,show 6-j+n = 6+(n-j) by omega]
        rfl
      by_cases h : n ≤ 6
      · rw [← Finset.sum_subset (Finset.range_mono (show n+1 ≤ 7 by omega)) (f:=w)
          (fun j hj hn => w0 j (by simp at hj; omega) (by simp at hn; omega))]
        exact Finset.sum_congr rfl fun j hj => same j (by simp at hj; omega) (by simp at hj; omega)
      · rw [← Finset.sum_subset (Finset.range_mono (show 7 ≤ n+1 by omega)) (f:=v)
          (fun j _ hj => v0 j (by simp at hj; omega))]
        exact Finset.sum_congr rfl fun j hj => same j (by simp at hj; omega) (by simp at hj; omega)
    have e := d.read_power hz n x
    rw [Infinity.evaluate,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Moments.read_apply] at e
    refine eq.trans (e.trans ?_)
    split <;> rfl
  exact full_inverse u d.S prod

#print axioms Data.full_series
end H4.Work.T05.OnFiber.Projective
end
