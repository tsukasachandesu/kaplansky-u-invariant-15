import H4Eq8UpperMap
import H4Eq8SweptBundle

/-! # The given upper model embeds into the swept line bundle

Use the full row on a product chart to insert the original field point.
The rational function field itself is never specialized to the ground field.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}

open Homogeneous

theorem SplitRow.specialize (R : SplitRow S n) {f : X ⟶ S} {g : X ⟶ projectiveSpace k 1}
    {b : X ⟶ projectiveSpace k n} (h : Homogeneous.Same (R.expand f (std g)) (std b))
    (z : Spec (.of L) ⟶ X) {u : Fin 2 → L} (hu : Reads u (z ≫ₘ g)) :
    Homogeneous.Same (scalarRow (fun l => atPoint (z ≫ₘ f) ⊤ le_top (R.c l) * u (R.side l)))
      (std (z ≫ₘ b)) := by
  have hs := h.base z
  rw [R.natural,std_read,std_read] at hs
  have t := R.congr (z ≫ₘ f) hu.same
  rw [R.at_field] at t
  exact t.trans hs

theorem row_at (a : Spec (.of L) ⟶ Spec (.of k)) (u : Fin 2 → L) (i : Fin 2) (hi : u i = 1) :
    ∃ g : Spec (.of L) ⟶ projectiveSpace k 1, g ≫ₘ projectiveMap k 1 = a ∧ Reads u g := by
  obtain ⟨g,e,h,v⟩ := row_point a u hi
  exact ⟨g,e,reads_of_pivot g i h v⟩

variable {p : P ⟶ Spec (.of k)} {V D : Source p} [Algebra k L] {ρ : L →ₐ[k] L}
    {x : Spec (.of L) ⟶ V.Y}
variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    {s : Stage V D ρ x} {d : ℤ} {Q : Square s d}

theorem Swept.expand_chart (M : Swept Q) (C : Sector Q) :
    ∃ j : C.line ⟶ M.T, IsPullback j C.down M.π C.W.ι ∧
      Homogeneous.Same (C.dir.expand C.down (std C.param)) (std (j ≫ₘ M.b)) := by
  have := M.integral
  have := M.proper
  have := C.integral
  have := C.line_integral
  have := properProjectiveMap k 1
  let R := C.dir.toSplitRow
  have h := (IsPullback.of_hasPullback (projectiveMap k 1) C.base).flip
  obtain ⟨z,ez,gz,hr⟩ := line_test h C.u C.generic C.ni C.nj C.r.1.property C.r.2.property
  have w : z ≫ₘ C.down ≫ₘ C.W.ι = M.z ≫ₘ M.π := by
    rw [← Category.assoc,show z ≫ₘ C.down = _ from ez,Category.assoc,C.point,M.base]
  obtain ⟨b,⟨eb,he⟩,-⟩ := classify (C.down ≫ₘ C.base) (R.sections C.down (std_regular C.param))
    (R.spans C.down (std_spans C.param))
  have same := R.specialize he z hr
  have mem := C.dir.swept C.ni C.nj _ ez M.row
  have eq : z ≫ₘ b = M.z ≫ₘ M.b := by
    apply Homogeneous.hom_ext
    · rw [Category.assoc,eb,Category.assoc M.z,← M.eq,← Category.assoc M.z,← w]
      simp only [Category.assoc,Sector.base]
    exact same.symm.trans mem.same
  have hv : Reads (sweep s.v s.w) (z ≫ₘ b) := by rw [eq]; exact M.row
  obtain ⟨j,ej,rj,gj⟩ := factor_row M.π M.b M.eq M.closed z gz M.z (C.down ≫ₘ C.W.ι) b
    (by rw [Category.assoc,eb]) w hv M.row
  rw [← rj] at he
  have hs : Homogeneous.Same (fun i => std (j ≫ₘ M.b) (R.pick i)) (std C.param) := by
    intro y
    obtain ⟨u,hu⟩ := he.symm y
    exact ⟨u,fun i => (hu (R.pick i)).trans (by rw [R.pick_eq])⟩
  refine ⟨j,split_pullback h M.π C.W.ι M.b j ej (z (IsLocalRing.closedPoint (RatFunc L))) ?_ R.pick hs,he⟩
  rw [← Scheme.Hom.comp_apply,gj,M.generic]

theorem Sector.line_point (C : Sector Q) (v : Fin 2 → L) (i : Fin 2) (hi : v i = 1) :
    ∃ t : Spec (.of L) ⟶ C.line, t ≫ₘ C.down = C.u ∧ Reads v (t ≫ₘ C.param) := by
  obtain ⟨g,eg,hg⟩ := row_at (C.u ≫ₘ C.base) v i hi
  let t := pullback.lift g C.u eg
  have et : t ≫ₘ C.param = g := pullback.lift_fst ..
  exact ⟨t,pullback.lift_snd ..,by rw [et]; exact hg⟩

theorem Swept.upper_point (M : Swept Q) :
    ∃ v : Spec (.of L) ⟶ M.T, v ≫ₘ M.π = Q.z ∧ v ≫ₘ M.b = s.z ≫ₘ s.g := by
  obtain ⟨C,_⟩ := Q.sector (genericPoint Q.B.Y)
  obtain ⟨j,hj,he⟩ := M.expand_chart C
  obtain ⟨t,et,ht⟩ := C.line_point ![1,s.v C.r.2.val / s.v C.r.1.val] 0 rfl
  have v := C.dir.toSplitRow.specialize he t ht
  rw [et] at v
  have h := C.dir.original C.ni C.nj s.row
  have base : (t ≫ₘ j) ≫ₘ M.π = Q.z := by
    rw [Category.assoc,hj.w,← Category.assoc,et,C.point]
  refine ⟨t ≫ₘ j,base,Homogeneous.hom_ext ?_ ?_⟩
  · rw [Category.assoc,← M.eq,← Category.assoc,base,← Q.base,Category.assoc,← Category.assoc,
      Q.point,Category.assoc,← s.eq,← Category.assoc s.z,s.point]
  · rw [Category.assoc]
    exact v.symm.trans h.same

theorem Swept.upper (M : Swept Q) :
    ∃ i : Q.A.Y ⟶ M.T, IsClosedImmersion i ∧ i ≫ₘ M.total.f = Q.A.f ∧
      i ≫ₘ M.b = Q.π ≫ₘ s.g ∧ Q.y ≫ₘ i ≫ₘ M.π = Q.z := by
  obtain ⟨v,ev,hv⟩ := M.upper_point
  obtain ⟨h,e,ey,eh,hc⟩ := Q.upper_over
  have hr : Reads s.v (Q.y ≫ₘ Q.π ≫ₘ s.g) := by rw [← Category.assoc,Q.lift]; exact s.row
  obtain ⟨i,ei,eb,ez⟩ := factor_row M.π M.b M.eq M.closed Q.y Q.gy v h (Q.π ≫ₘ s.g)
    e (ey.trans ev.symm) hr (by rw [hv]; exact s.row)
  let a := pullback.lift M.π M.b M.eq
  have w : i ≫ₘ a = pullback.lift h (Q.π ≫ₘ s.g) e := by
    apply pullback.hom_ext <;> simp only [a,Category.assoc,pullback.lift_fst,pullback.lift_snd,ei,eb]
  have : IsClosedImmersion (i ≫ₘ a) := w.symm ▸ hc
  have := M.closed
  exact ⟨i,IsClosedImmersion.of_comp i a,by change i ≫ₘ M.π ≫ₘ Q.B.f = _; rw [← Category.assoc,ei,eh],
    eb,by rw [ei,ey]⟩

#print axioms SplitRow.specialize
#print axioms Swept.expand_chart
#print axioms Sector.line_point
#print axioms Swept.upper_point
#print axioms Swept.upper
end H4.LM.Corrected.Pencil.Diagonal
end
