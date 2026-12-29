import H4SeedBasis

/-!
# 基底と上三角補助変数の空間の表現可能性

普遍点を明示し、任意の可換環上の適合基底がただ一つの環準同型から
得られることを証明する。体値点での比較に限定しない。
-/
noncomputable section
open AlgebraicGeometry Kap15 MvPolynomial Matrix
open scoped nonZeroDivisors
namespace H4.Generic.Cycles.Diagonal
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A]

theorem coordinates_ext {u v : L →+* A}
    (hm : u.mapMatrix (ι.mapMatrix M) = v.mapMatrix (ι.mapMatrix M))
    (hb : u.mapMatrix (ι.mapMatrix B) = v.mapMatrix (ι.mapMatrix B)) : u = v := by
  apply IsLocalization.ringHom_ext den
  refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
  rintro (⟨i,j⟩ | ⟨⟨i,j⟩,hij,hj⟩)
  · exact congrArg (fun a : Mat A => a i j) hm
  · have e : B i j = X (.inr ⟨(i,j),hij,hj⟩) := by
      simp only [B,Matrix.of_apply,min_eq_left hij,max_eq_right hij,dif_pos hj]
    rw [← e]
    exact congrArg (fun a : Mat A => a i j) hb

theorem map_gram {V : Type} [CommRing V] (u : V →+* A) (x : K₀ →+* V) (g : Mat V) :
    u.mapMatrix (gram (x ∘ coeff₀) g) = gram (u.comp x ∘ coeff₀) (u.mapMatrix g) := by
  have h : u.mapMatrix (diagonal (x ∘ coeff₀)) = diagonal (u.comp x ∘ coeff₀) := by
    ext i j
    change u (diagonal _ i j) = _
    by_cases e : i = j <;> simp [e]
  rw [gram,map_mul,map_mul,h]; rfl

/-- 任意の可換環 A で、環準同型 L → A は基底と補助変数を与える。 -/
theorem Adapted.map {V : Type} [CommRing V] {x : K₀ →+* V} {g t : Mat V}
    (h : Adapted x g t) (u : V →+* A) :
    Adapted (u.comp x) (u.mapMatrix g) (u.mapMatrix t) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · rw [← u.map_det]; exact h.basis.map u
  · intro i j hj
    change u (t i j) = _
    rw [h.upper.below i j hj,map_zero]
  · intro i; change u (t i i) = _; rw [h.upper.diag,map_one]
  · intro i j hi hj
    rw [← map_gram]
    change u (gram _ _ i j) = _
    rw [h.zero i j hi hj,map_zero]

private theorem point_ext {x : K₀ →+* L} {G T : Mat L}
    (eqM : G * ι.mapMatrix M = T)
    (eqB : gram (x ∘ coeff₀) G = ι.mapMatrix B)
    {y : K₀ →+* A} {g t : Mat A} (h : Adapted y g t)
    {u v : L →+* A}
    (hu : u.comp x = y ∧ u.mapMatrix G = g ∧ u.mapMatrix T = t)
    (hv : v.comp x = y ∧ v.mapMatrix G = g ∧ v.mapMatrix T = t) : u = v := by
  apply coordinates_ext
  · apply (g.isUnit_iff_isUnit_det.mpr h.basis).mul_left_cancel
    calc
      _ = t := by rw [← hu.2.1,← map_mul,eqM,hu.2.2]
      _ = _ := by rw [← hv.2.1,← map_mul,eqM,hv.2.2]
  · rw [← eqB,map_gram,map_gram,hu.1,hv.1,hu.2.1,hv.2.1]

/-- 上三角行列を加えた適合基底の普遍点とその一意性。 -/
theorem represents :
    ∃ (x : K₀ →+* L) (G T : Mat L), Adapted x G T ∧
      ∀ (A : Type) [CommRing A] (y : K₀ →+* A) (g t : Mat A), Adapted y g t →
        ∃! u : L →+* A, u.comp x = y ∧ u.mapMatrix G = g ∧ u.mapMatrix T = t := by
  obtain ⟨D,T,w,p⟩ := universal
  obtain ⟨G,hG,eqM,eqB⟩ := w.coordinates
  refine ⟨w.base,G,T,hG,?_⟩
  intro A _ y g t h
  obtain ⟨f,a,he⟩ := h.coordinates
  have ht : a.eval.mapMatrix T = t := Matrix.ext fun i j =>
    (p.compat A f _ _ a i i.isLt).2 j
  have hx : a.eval.comp w.base = y := by
    apply IsLocalization.ringHom_ext R₀⁰
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    intro i
    change a.eval (w.base (coeff₀ i)) = y (coeff₀ i)
    rw [w.coeff]
    exact (p.compat A f _ _ a i i.isLt).1
  have hg : a.eval.mapMatrix G = g := by
    have hu : IsUnit (f.mapMatrix M) := (f.mapMatrix M).isUnit_iff_isUnit_det.mpr (by
      rw [← f.map_det]; exact a.det)
    apply hu.mul_right_cancel
    have hm : f.mapMatrix M = a.eval.mapMatrix (ι.mapMatrix M) :=
      Matrix.ext fun i j => (a.eval_ι _).symm
    rw [he,hm,← map_mul,eqM,ht]
  exact ⟨a.eval,⟨hx,hg,ht⟩,fun _ hu => point_ext eqM eqB h hu ⟨hx,hg,ht⟩⟩

#print axioms represents
end H4.Generic.Cycles.Diagonal
end
