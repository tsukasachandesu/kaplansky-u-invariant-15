import H4SeedDiagonal

/-!
# 一般対角形式に適合する基底

g の最初の 6 列が全等方となる条件は Gram 行列の左上ブロックの消滅。
補助変数は上三角行列 t の対角より上の 105 成分のみ。
-/
noncomputable section
open AlgebraicGeometry Kap15 MvPolynomial Matrix
open scoped nonZeroDivisors
namespace H4.Generic.Cycles.Diagonal
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] {f : R →+* A} {d : I → A} {t : Mat A}

def gram (d : I → A) (g : Mat A) := gᵀ * diagonal d * g

theorem gram_symm (d : I → A) (g : Mat A) : (gram d g)ᵀ = gram d g := by
  simp only [gram,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

structure Upper (t : Mat A) : Prop where
  below : ∀ i j, j < i → t i j = 0
  diag : ∀ i, t i i = 1

theorem Upper.unit (u : Upper t) : IsUnit t.det := by
  have h : t.IsUpperTriangular := fun i j e => u.below i j e
  rw [Matrix.det_of_isUpperTriangular h]
  simp [u.diag]

/-- Gram 行列の各成分の和を対角成分で分ける。 -/
theorem gram_entry (d : I → A) (u : Upper t) (i j : I) :
    gram d t i j = (∑ k ∈ Finset.Iio i, d k * t k i * t k j) + d i * t i j := by
  let v := fun k => d k * t k i * t k j
  have e : gram d t i j = ∑ k, v k := by
    rw [gram,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal,transpose_apply,mul_comm (t k i)]
  rw [e, ← Finset.sum_subset (Finset.subset_univ (insert i (Finset.Iio i)))
    (f:=v) (by
      intro k _ h
      have hi : i < k := lt_of_not_ge fun hk => h (by
        rcases hk.eq_or_lt with rfl | hj
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_Iio.mpr hj))
      simp [v,u.below k i hi]),Finset.sum_insert (by simp),add_comm]
  simp [v,u.diag]

theorem Frame.upper (w : Frame f d t) : Upper t :=
  ⟨fun i => (w.rows i).below, fun i => (w.rows i).diag⟩

theorem Frame.gram_eq (w : Frame f d t) : f.mapMatrix S = gram d t := by
  have h (i j : I) (hij : i ≤ j) : f (S i j) = gram d t i j := by
    rw [gram_entry d w.upper,add_comm]
    exact sub_eq_iff_eq_add.mp ((w.rows i).eq j hij)
  have symm : Sᵀ = S := by
    have hb : Bᵀ = B := Matrix.ext fun i j => B_symm j i
    simp only [S,transpose_mul,transpose_transpose,hb,Matrix.mul_assoc]
  ext i j
  change f (S i j) = _
  rcases le_total i j with he | he
  · exact h i j he
  · exact (congrArg f (congrArg (fun a : Mat R => a j i) symm)).trans
      ((h j i he).trans (congrArg (fun a : Mat A => a i j) (gram_symm d t)))

theorem map_S (f : R →+* A) :
    f.mapMatrix S = (f.mapMatrix M)ᵀ * f.mapMatrix B * f.mapMatrix M := by
  rw [S,map_mul,map_mul]; rfl

theorem gram_mul (d : I → A) (a b : Mat A) :
    gram d (a*b) = bᵀ * gram d a * b := by
  simp only [gram,transpose_mul,Matrix.mul_assoc]

structure Adapted (x : K₀ →+* A) (g t : Mat A) : Prop where
  basis : IsUnit g.det
  upper : Upper t
  zero : ∀ i j : I, i.val < 6 → j.val < 6 → gram (x ∘ coeff₀) g i j = 0

theorem Frame.coordinates (w : Frame f d t) :
    ∃ g : Mat A, Adapted w.base g t ∧ g * f.mapMatrix M = t ∧
      gram (w.base ∘ coeff₀) g = f.mapMatrix B := by
  let a := f.mapMatrix M
  have ha : IsUnit a.det := by rw [show a = f.mapMatrix M from rfl, ← f.map_det]; exact w.det
  let g := t * a⁻¹
  have he : g * a = t := a.nonsing_inv_mul_cancel_right t ha
  have hg : gram d g = f.mapMatrix B := by
    have hl : IsUnit aᵀ := aᵀ.isUnit_iff_isUnit_det.mpr (by rwa [det_transpose])
    apply (a.isUnit_iff_isUnit_det.mpr ha).mul_right_cancel
    apply hl.mul_left_cancel
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← gram_mul,he,← w.gram_eq,map_S]
  have hd : w.base ∘ coeff₀ = d := funext w.coeff
  rw [← hd] at hg
  refine ⟨g,⟨?_,w.upper,?_⟩,he,hg⟩
  · unfold g; rw [det_mul]; exact w.upper.unit.mul (a.isUnit_nonsing_inv_det ha)
  · intro i j hi hj
    rw [hg]
    change f (B i j) = 0
    rw [B_zero i j hi hj,map_zero]

private theorem coords_exist (a b : Mat A) (q : ℚ →+* A)
    (hb : bᵀ = b) (hz : ∀ i j : I, i.val < 6 → j.val < 6 → b i j = 0) :
    ∃ f : R →+* A, f.comp C = q ∧ f.mapMatrix M = a ∧ f.mapMatrix B = b := by
  let v : Coord → A := Sum.elim (fun p => a p.1 p.2) (fun p => b p.val.1 p.val.2)
  refine ⟨eval₂Hom q v,by ext; simp,?_,?_⟩
  · ext i j
    change eval₂Hom q v (X (.inl (i,j))) = _
    rw [eval₂Hom_X']; rfl
  · ext i j
    change eval₂Hom q v (B i j) = _
    simp only [B,Matrix.of_apply]
    split
    · rw [eval₂Hom_X']
      change b (min i j) (max i j) = _
      rcases le_total i j with e | e
      · rw [min_eq_left e,max_eq_right e]
      · rw [min_eq_right e,max_eq_left e]; exact congrArg (fun a : Mat A => a i j) hb
    · next h =>
      rw [map_zero,hz i j (by simp at h; omega) (by simp at h; omega)]

theorem Adapted.coordinates {x : K₀ →+* A} {g : Mat A} (h : Adapted x g t) :
    ∃ f : R →+* A, Frame f (x ∘ coeff₀) t ∧ g * f.mapMatrix M = t := by
  let a := g⁻¹ * t
  let b := gram (x ∘ coeff₀) g
  let u := x.comp (algebraMap R₀ K₀)
  obtain ⟨f,hq,ha,hb⟩ := coords_exist a b (u.comp C) (gram_symm _ _) h.zero
  have he : g * f.mapMatrix M = t := by rw [ha]; exact g.mul_nonsing_inv_cancel_left t h.basis
  refine ⟨f,⟨?_,?_,?_⟩,he⟩
  · rw [f.map_det,ha,show a = g⁻¹ * t from rfl,det_mul]
    exact (g.isUnit_nonsing_inv_det h.basis).mul h.upper.unit
  · intro p hp
    have ee : eval₂Hom (f.comp C) (x ∘ coeff₀) = u := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · rw [eval₂Hom_C,hq]; rfl
      · rw [eval₂Hom_X']; rfl
    rw [ee]
    exact (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective R₀ K₀)).mpr hp)).map x
  · intro i
    refine ⟨h.upper.below i,h.upper.diag i,fun j _ => ?_⟩
    have e : f.mapMatrix S = gram (x ∘ coeff₀) t := by
      rw [map_S,hb,show b = gram _ g from rfl,← gram_mul,he]
    unfold remEntry
    change (f.mapMatrix S) i j - _ = _
    rw [e,gram_entry _ h.upper,add_sub_cancel_left]

#print axioms Frame.coordinates
#print axioms Adapted.coordinates
end H4.Generic.Cycles.Diagonal
end
