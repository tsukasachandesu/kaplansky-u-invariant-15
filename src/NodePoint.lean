import NodeChart

/-!
# The point where the two lines meet
-/

namespace Kap15.Line
open Polynomial
variable {F E : Type} [Field F] [Field E] [Algebra F E]
    {b : Fin 16 → F} {x y : Fin 15 → E}

theorem meet_at {u v : E} (hv : v ≠ 0) :
    ∃ t : E, (lin u v).eval t = 0 ∧ ∀ r : E[X], r.eval t = 0 → lin u v ∣ r := by
  let t := -(u/v)
  have he : lin u v = C v * (X - C t) := by
    rw [lin,mul_sub,←C.map_mul,show v*t = -u by
        unfold t;rw [mul_neg,mul_div_cancel₀ _ hv],map_neg,sub_neg_eq_add]
  refine ⟨t,by rw [he];simp,fun r hr => ?_⟩
  rw [he,mul_comm]
  exact (IsUnit.mul_right_dvd (hv.isUnit.map C)).mpr (dvd_iff_isRoot.mpr hr)

theorem meeting [CharZero F] [CharZero E] (hb : Aniso b) (h : OnLine b x y)
    {D : Poly14 F} (hD : ¬chartRatio b ∣ D) :
    let l := lin (x (Fin.last 14)) (y (Fin.last 14))
    ∃ t : E, l.eval t = 0 ∧ (∀ r : E[X], r.eval t = 0 → l ∣ r) ∧
      (restrict F (front x) (front y) D).eval t ≠ 0 := by
  intro l
  obtain ⟨t,ht,hh⟩ := meet_at (u := x (Fin.last 14)) (last_ne h hb)
  refine ⟨t,ht,hh,fun he => hD ?_⟩
  let f := AlgHom.id F E
  let j := evalRingHom t
  have hj (v : E) : j (C v) = f v := eval_C
  have hq : j (restrict F (front x) (front y) (chartRatio b)) = 0 := by
    rw [←neg_neg (restrict F (front x) (front y) (chartRatio b)),←square_restrict h,
      map_neg,map_pow]
    change -((lin (x (Fin.last 14)) (y (Fin.last 14))).eval t ^ 2) = 0
    rw [ht];ring
  change j (restrict F (front x) (front y) D) = 0 at he
  rw [map_restrict f j hj x y] at hq he
  exact kernel_dvd ((h.map f).finite (diag_ne hb) (const_ne hb) (j X))
    (branch_prime hb) hq he

end Kap15.Line
#print axioms Kap15.Line.meeting
