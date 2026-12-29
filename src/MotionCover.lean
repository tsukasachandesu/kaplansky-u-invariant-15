import MotionGlobal

/-! An isotropic nondegenerate diagonal form supplies enough chart axes. -/
noncomputable section
namespace Kap15.Moving
open QuadraticMap

variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ]

theorem coord_single (a x : σ → F) (i : σ) :
    polar (diagonal a F) x (Pi.single i 1) = (2 * a i) * x i := by
  simp only [polar,diagonal,weightedSumSquares_apply,smul_eq_mul,
    Pi.add_apply,← Finset.sum_sub_distrib,Algebra.algebraMap_self_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same];ring
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

variable [NeZero (2 : F)] {a u : σ → F}

theorem null_partner (ha : ∀ i, a i ≠ 0) (hu : diagonal a F u = 0) (hn : u ≠ 0) :
    ∃ e : σ → F, diagonal a F e = 0 ∧ polar (diagonal a F) u e = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  let q := diagonal a F
  let d := (2*a i) * u i
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (NeZero.ne 2) (ha i)) hi
  let w := d⁻¹ • (Pi.single i 1 : σ → F)
  have hw : polar q u w = 1 := by
    unfold w
    rw [polar_smul_right,smul_eq_mul]
    exact (congrArg (d⁻¹ * ·) (coord_single a u i)).trans (inv_mul_cancel₀ hd)
  have hw' : patch q u w 0 = w - q w • u := by simp [patch,tangent,polar]
  refine ⟨patch q u w 0, patch_q q u w 0 hu hw, ?_⟩
  change polar q u (patch q u w 0) = 1
  rw [hw',polar_sub_right,hw,polar_smul_right,polar_self,show q u = 0 from hu]
  simp

theorem axes_exist (ha : ∀ i, a i ≠ 0) (hu : diagonal a F u = 0) (hn : u ≠ 0) :
    ∃ U E : Option (Option σ) → σ → F, (∀ k, diagonal a F (U k) = 0) ∧
      (∀ k, polar (diagonal a F) (U k) (E k) = 1) ∧ FullAxes a U := by
  obtain ⟨e,hq,he⟩ := null_partner ha hu hn
  let q := diagonal a F
  let x := fun i => (Pi.single i 1 : σ → F)
  let y (i) := e + tangent q u e (x i)
  let U : Option (Option σ) → σ → F := fun k => k.elim u fun t =>
    t.elim e fun i => patch q u e (x i)
  let E : Option (Option σ) → σ → F := fun k => k.elim e fun _ => u
  refine ⟨U,E,?_,?_,?_⟩
  · rintro (_|(_|i))
    · exact hu
    · exact hq
    · exact patch_q q u e _ hu he
  · rintro (_|(_|i))
    · exact he
    · exact (polar_comm q e u).trans he
    · change polar q (y i - q (y i) • u) u = 1
      have hj : polar q (y i) u = 1 := by
        rw [polar_comm,show y i = e + tangent q u e (x i) from rfl,polar_add_right,
          tangent_perp q u e _ he,add_zero]
        exact he
      rw [polar_sub_left,polar_smul_left,polar_self,show q u = 0 from hu,hj]
      simp
  · intro i
    let d := (2*a i)⁻¹
    let s : Option (Option σ) → F := fun k => k.elim (d * q (y i)) fun t =>
      t.elim (d * (polar q u (x i) - 1)) fun m => if m = i then d else 0
    refine ⟨s,fun j => ?_⟩
    have id : d * polar q (x i) (x j) = if j = i then 1 else 0 := by
      have h := coord_single a (x i) j
      change polar q (x i) (x j) = _ at h
      rw [h]
      by_cases hji : j = i
      · subst j
        simpa only [x,Pi.single_eq_same,mul_one,if_true] using
          inv_mul_cancel₀ (mul_ne_zero (NeZero.ne (2:F)) (ha i))
      · simp [x,Pi.single_eq_of_ne hji,hji]
    rw [← id,Fintype.sum_option,Fintype.sum_option]
    change d*q (y i)*polar q u (x j) + (d*(polar q u (x i)-1)*polar q e (x j) +
      ∑ m, (if m = i then d else 0)*polar q (patch q u e (x m)) (x j)) = _
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [show patch q u e (x i) = y i - q (y i) • u from rfl,
      polar_sub_left,polar_smul_left]
    have py : polar q (y i) (x j) = polar q e (x j) +
        (polar q (x i) (x j) - polar q u (x i) * polar q e (x j)) := by
      unfold y tangent
      rw [polar_add_left,polar_sub_left,polar_smul_left,smul_eq_mul]
    rw [py,smul_eq_mul]
    ring

#print axioms axes_exist
end Kap15.Moving
end

