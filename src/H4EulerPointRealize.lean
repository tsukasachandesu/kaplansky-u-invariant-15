import H4EulerPointProduct

/-! # 直交する六列を環に値をとる点として実現する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.EulerGeometry.Rays H4.Work.T17
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}

namespace Scales
variable (c : Scales f) (b : F →+* R)

theorem write_map (g : R →+* S) (u : Column R) :
    g ∘ c.write b u = c.write (g.comp b) (Column.map g u) := by
  rw [← c.write_read (g.comp b) (g ∘ c.write b u),read_map,read_write]

def axes (i : Col) : V → R := c.write b (Column.axis R i)

theorem axes_map (g : R →+* S) (i : Col) :
    g ∘ c.axes b i = c.axes (g.comp b) i := by
  rw [axes,axes,write_map]
  simp [Column.map,Column.axis,apply_ite g]
  rfl

theorem axes_lo (i j : Col) :
    c.axes b i (lo j) = if j = i then b (2*c.a j)⁻¹ else 0 := by
  simp [axes,write,Column.axis,mul_ite]

theorem axes_unit (i : Col) : IsUnit (c.axes b i (lo i)) := by
  rw [axes_lo,if_pos rfl]
  have := charZero_stage f
  exact (isUnit_iff_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero (c.left_ne i)))).map _

theorem axes_det : IsUnit (Gr.rows pivot (matrixOf (c.axes b))).det := by
  have e : Gr.rows pivot (matrixOf (c.axes b)) =
      Matrix.diagonal (fun i => c.axes b i (lo i)) := by
    ext j i
    change c.axes b i (lo j) = _
    by_cases h : j = i
    · subst j
      rw [Matrix.diagonal_apply_eq]
    rw [axes_lo,if_neg h,Matrix.diagonal_apply_ne _ h]
  rw [e,Matrix.det_diagonal]
  exact IsUnit.prod_univ_iff.mpr (c.axes_unit b)

theorem from_pair {u v : Column R}
    (h : Column.pair (rest f b) u v = 0) :
    ∑ i, b (coeff f i) * c.write b u i * c.write b v i = 0 := by
  have := charZero_stage f
  have two : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : F) ≠ 0)).map b
  apply two.mul_right_inj.mp
  rw [mul_zero]
  have he : 2 * ∑ i, b (coeff f i) * c.write b u i * c.write b v i =
      Column.pair (rest f b) (c.read b (c.write b u)) (c.read b (c.write b v)) :=
    c.polar b _ _
  rwa [read_write,read_write,h] at he

end Scales

abbrev spec (b : F →+* R) := Spec.map (CommRingCat.ofHom b)
abbrev gamma (R : Type) [CommRing R] : R →+* Γ(Spec (.of R),⊤) :=
  (Scheme.ΓSpecIso (.of R)).inv.hom

theorem spec_read (b : F →+* R) (a : F) : Segre.read (spec b) a = gamma R (b a) := by
  unfold Segre.read spec
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

variable {D : Source (Family.proj f)} {r : Col → (D.Y ⟶ (bundle f).Y)}
    (p : ProductOver (bundle f) D r) (c : Scales f)

abbrev Realizes (r : Col → (D.Y ⟶ (bundle f).Y)) (b : F →+* R)
    (v : Col → V → R) (t : Spec (.of R) ⟶ D.Y) :=
  HasRows r (spec b) (fun i => gamma R ∘ v i) t

include p in
theorem realize (b : F →+* R) (u : Col → Column R)
    (h : IsUnit (Gr.rows pivot (matrixOf fun i => c.write b (u i))).det)
    (units : ∀ i, IsUnit (c.write b (u i) (lo i)))
    (q : ∀ i j, Column.pair (Scales.rest f b) (u i) (u j) = 0) :
    ∃ t, Realizes r b (fun i => c.write b (u i)) t := by
  apply product_point p
  · rw [← det_map]
    exact h.map _
  · intro i j
    have e := congrArg (gamma R) (c.from_pair b (q i j))
    simp only [map_sum,map_mul,map_zero] at e
    simpa only [Function.comp_apply,spec_read] using e
  · exact fun i => (units i).map _

#print axioms Scales.axes_det
#print axioms realize

theorem on_spec {t : Spec (.of R) ⟶ D.Y} {b : F →+* R} {v : Col → V → R}
    (h : Realizes r b v t) (g : R →+* S) :
    Realizes r (g.comp b) (fun i => g ∘ v i) (Spec.map (CommRingCat.ofHom g) ≫ₘ t) := by
  have e := HasRows.pull h (Spec.map (CommRingCat.ofHom g))
  have m : (fun i => (Spec.map (CommRingCat.ofHom g)).appTop.hom ∘ (gamma R ∘ v i)) =
      (fun i => gamma S ∘ (g ∘ v i)) := by
    funext i j
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g)).symm) (v i j)
  rw [m] at e
  rw [Realizes,spec,CommRingCat.ofHom_comp,Spec.map_comp]
  exact e

include p in
theorem axis_ext (b : F →+* R) {t u : Spec (.of R) ⟶ D.Y}
    (ht : Realizes r b (c.axes b) t) (hu : Realizes r b (c.axes b) u) : t = u := by
  apply product_ext p _ _ ht hu
  · rw [← det_map]
    exact (c.axes_det b).map _
  · exact fun i => (c.axes_unit b i).map _

include p in
theorem axis_point :
    ∃ t, Realizes r (RingHom.id F) (c.axes (RingHom.id F)) t := by
  apply realize p c (RingHom.id F) (Column.axis F) (c.axes_det _) (c.axes_unit _)
  intro i j
  simp [Column.pair,Column.axis]

open Motion
def moving (a : Slot) (i : Col) := c.write (Motion.base F) (move F a i)

theorem reduced (a : Slot) (i : Col) : reduce F ∘ moving c a i = c.axes (RingHom.id F) i := by
  rw [moving,Scales.write_map,fixed,base_reduce]
  rfl

include p in
theorem moving_point (a : Slot) : ∃ t, Realizes r (Motion.base F) (moving c a) t := by
  have check (x : DualNumber F) : IsUnit (reduce F x) → IsUnit x :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  apply realize p c (Motion.base F) (move F a) _ _ (Motion.pairing F a _)
  · apply check
    rw [det_map,show (fun i => reduce F ∘ c.write (Motion.base F) (move F a i)) =
      c.axes (RingHom.id F) from funext (reduced c a)]
    exact c.axes_det _
  intro i
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  change IsUnit ((reduce F ∘ moving c a i) (lo i))
  rw [reduced]
  exact c.axes_unit _ _

include p in
theorem motion_at_axis {a : Slot} {t : Spec (.of (DualNumber F)) ⟶ D.Y}
    {u : Spec (.of F) ⟶ D.Y} (ht : Realizes r (Motion.base F) (moving c a) t)
    (hu : Realizes r (RingHom.id F) (c.axes (RingHom.id F)) u) :
    Spec.map (CommRingCat.ofHom (reduce F)) ≫ₘ t = u := by
  apply axis_ext p c _ _ hu
  have h := on_spec ht (reduce F)
  simp only [reduced,base_reduce] at h
  exact h

#print axioms axis_point
#print axioms moving_point
#print axioms motion_at_axis

end H4.Stacks433.Two.Ground.PointCut
end
