import H4A5Virtual

/-! # 法直線を掛けた Segre 作用から Chern 作用の等式へ -/
noncomputable section
open PowerSeries H4.LM.Todd H4.Work.T06
namespace H4.Stacks433.A5
variable {R : Type} [Ring R]

private def Agree (u v : PowerSeries R) : Prop := ∀ n, n ≤ 6 → coeff n u = coeff n v

private theorem Agree.mul {u v t w : PowerSeries R} (e : Agree u v) (h : Agree t w) :
    Agree (u * t) (v * w) := by
  intro n hn
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have eq : i+j = n := by simpa using hij
  rw [e i (by omega),h j (by omega)]

private theorem left_right (a : ℕ → R) :
    totalSix a * virtualSeries (fun _ => 0) a = 1 ∧
    virtualSeries (fun _ => 0) a * totalSix a = 1 := by
  have z : totalSix (fun _ => (0 : R)) = 1 := by
    ext n
    simp only [totalSix,coeff_mk,coeff_one,ite_self]
  rw [virtualSeries,z,one_mul,mul_invOfUnit _ _ (total_constant a),
    invOfUnit_mul _ _ (total_constant a)]
  exact ⟨rfl,rfl⟩

def rightLine (a : ℕ → R) (x : R) : ℕ → R
  | 0 => 1
  | j+1 => a (j+1) + a j * x

theorem remove_line (a : ℕ → R) (x : R) (ha : a 0 = 1) (n : ℕ) (hn : n+1 ≤ 6) :
    addLine (virtual (fun _ => 0) (rightLine a x)) x (n+1) =
      virtual (fun _ => 0) a (n+1) := by
  let u := totalSix a
  let f : PowerSeries R := 1 + C x * X
  let v := totalSix (rightLine a x)
  let b := virtualSeries (fun _ => 0) a
  let d := virtualSeries (fun _ => 0) (rightLine a x)
  have hu (j : ℕ) (hj : j ≤ 6) : coeff j u = a j := by
    unfold u
    rw [totalSix,coeff_mk,if_pos hj]
    split
    · subst j; exact ha.symm
    · rfl
  have h : Agree (u * f) v := by
    intro j hj
    cases j with
    | zero =>
      simp only [coeff_zero_eq_constantCoeff_apply,u,v,f,map_mul,map_add,map_one,constantCoeff_X,
        total_constant,mul_zero,add_zero,one_mul]
    | succ j =>
      unfold f v
      rw [mul_add,mul_one,← mul_assoc,map_add,coeff_succ_mul_X,coeff_mul_C,hu _ hj,hu _ (by omega),
        totalSix,coeff_mk,if_neg (Nat.succ_ne_zero _),if_pos hj,rightLine]
  have e := (Agree.mul (u:=b) (v:=b) (fun _ _ => rfl) h).mul
    (t:=d) (w:=d) (fun _ _ => rfl) (n+1) hn
  have hb : b * u = 1 := (left_right a).2
  have hd : v * d = 1 := (left_right _).1
  rw [← mul_assoc b u,hb,one_mul,mul_assoc b v,hd,mul_one] at e
  unfold f at e
  rw [add_mul,one_mul,mul_assoc,map_add,coeff_C_mul,coeff_succ_X_mul] at e
  exact e

#print axioms remove_line
end H4.Stacks433.A5
end
