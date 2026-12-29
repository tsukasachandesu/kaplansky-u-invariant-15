import H4Eq9Plane
import H4Eq9DirRegular

/-! # 式 (9)　標準枠の基底変換と六つの切断 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Kap15
open H4.Generic.Cycles H4.Generic.IncidenceChart H4.Work.T17 H4.Work.T10.Family
open H4.LM H4.LM.Bertini H4.Stacks433.Eq9Dir H4.Stacks433.Homogeneous
open H4.Stacks433.Two.Ground Hironaka
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000

section
variable {R : Type} [CommRing R]

theorem on_span {E A : Matrix V U R} {B : Matrix U V R} {C : Matrix U U R}
    (ha : A = E * C) (hb : B * A = 1) (v : U → R) : A *ᵥ (B *ᵥ (E *ᵥ v)) = E *ᵥ v := by
  have e : (B * E) * C = 1 := by rw [Matrix.mul_assoc,← ha,hb]
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc A,ha,Matrix.mul_assoc E,
    mul_eq_one_comm.mp e,Matrix.mul_one]

theorem iso_span {E A : Matrix V U R} {C : Matrix U U R} {D : Matrix V V R}
    (ha : A = E * C) (he : Eᵀ * D * E = 0) : Aᵀ * D * A = 0 := by
  rw [ha,transpose_mul,Matrix.mul_assoc Cᵀ,Matrix.mul_assoc Cᵀ,← Matrix.mul_assoc (Eᵀ * D),
    he,Matrix.zero_mul,Matrix.mul_zero]
end

variable {F : Type} [Field F] {f : K₀ →+* F} {X Y : Scheme.{0}}
    {g : X ⟶ model f} (A : Rows X (Fin 6)) (ha : ∀ i, inside g (A.a i))

include ha in
theorem project_inside {v : Vec X} (hv : inside g v) (j : Fin 15) (x : X) :
    project A.a A.b v j x = 0 := by
  obtain ⟨c,hx⟩ := Eq9Dir.exists_chart f (g x)
  have h := on_span (columns_expression A ha x c hx) (A.left x)
  obtain ⟨u,hu⟩ := hv x c hx
  specialize h u
  rw [← hu] at h
  exact sub_eq_zero.mpr (congrFun h.symm j)

include ha in
theorem isotropic (x : X) : (A.cols x)ᵀ * diagonal (fun j =>
    stalkAlgebraMap F (CategoryStruct.comp g (proj f)) x (coeff f j)) * A.cols x = 0 := by
  obtain ⟨c,hx⟩ := Eq9Dir.exists_chart f (g x)
  apply iso_span (columns_expression A ha x c hx)
  have e : (Eq9Dir.form f (g x)).map (g.stalkMap x).hom = diagonal (fun j =>
      stalkAlgebraMap F (CategoryStruct.comp g (proj f)) x (coeff f j)) := by
    ext v w
    by_cases h : v = w
    · subst w; simp only [Matrix.map_apply,Eq9Dir.form,diagonal_apply_eq,const_pull]
    · simp [Eq9Dir.form,h]
  have r := congrArg (fun m => m.map (g.stalkMap x).hom) (c.isotropic (g x) hx)
  simp only [Matrix.map_mul,transpose_map,e,Matrix.map_zero _ (map_zero _)] at r
  exact r

def diagUnits (g : X ⟶ model f) (x : X) (j : Fin 15) : (LocalRing x)ˣ :=
  Units.map (stalkAlgebraMap F (CategoryStruct.comp g (proj f)) x).toMonoidHom
    (Units.mk0 (coeff f j) (coeff_ne f j))

theorem diag_regular [CharZero F] (g : X ⟶ model f) (x : X) (j : Fin 15) :
    GermAt x (fun z => (diagUnits g z j).val) ∧ GermAt x (fun z => ((diagUnits g z j)⁻¹).val) := by
  exact ⟨germ_const_point _ (coeff f j) x,germ_const_point _ (coeff f j)⁻¹ x⟩

variable [CharZero F] {S : Place (proj f)} {D : Source (proj f)} {H : Line D.Y}
    (w : Witness (A := Two.Ground.bundle f) (hyperplane f) H S)

theorem six_test (R : Rows S.X (Fin 6)) (mem : ∀ i, inside S.g (R.a i))
    (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 3) :
    powerSum b (w.six.op (hyperplane f) 6) (w.six.op (hyperplane f) 7) (w.six.op (hyperplane f) 8) =
      -(∑ i, (-H4.Work.T06.first (R.L i) S.qp 0)^b) := by
  obtain ⟨v,h,g,pv⟩ := six_column f
  let a := w.six
  apply row_test a.space ((hyperplane f).pull a.top) R (v := Homogeneous.read a.top v)
    (fun i => section_read (h i) a.top) (g.base a.top) ((atlas f).base_change_line S.t a.sq)
    (by simp) _ b lo hi
  apply project_inside (g := CategoryStruct.comp a.space.f S.g)
  · exact fun i => inside_pull (mem i) a.space.f
  · rw [← a.sq.w]; exact inside_pull pv a.top

#print axioms on_span
#print axioms iso_span
#print axioms project_inside
#print axioms isotropic
#print axioms diag_regular
#print axioms six_test
end H4.Stacks433.Eq9
end
