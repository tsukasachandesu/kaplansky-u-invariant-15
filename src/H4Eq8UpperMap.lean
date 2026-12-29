import H4Eq8SegreRead
import H4Eq8Square

/-! # The upper graph as a closed scheme over the actual lower model

Recover the mixed row from the closed Segre immersion. The original two
closed graphs then detect the immersion over the lower model.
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

variable {p : P ⟶ Spec (.of k)} {V D : Source p} [Algebra k L] {ρ : L →ₐ[k] L}
    {x : Spec (.of L) ⟶ V.Y}
variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    {s : Stage V D ρ x} {d : ℤ}

abbrev Square.index (Q : Square s d) : Idx Q.m × Idx s.n ≃ Idx Q.t :=
  (Equiv.prodCongr Q.r (Equiv.refl _)).trans Q.o.symm

theorem Square.product_map (Q : Square s d) :
    ∃ m : Q.A.Y ⟶ Segre.pair k Q.m s.n, m ≫ₘ left k Q.m s.n = Q.H ∧
      Reads (nextRow s.v s.w ∘ Q.o) ((Q.y ≫ₘ m) ≫ₘ morphism k Q.m s.n Q.index) := by
  have h : Reads s.v (Q.y ≫ₘ Q.π ≫ₘ s.g) := by rw [← Category.assoc,Q.lift]; exact s.row
  obtain ⟨a,ea,ha⟩ := square_row _ _ h
  obtain ⟨i,_,hi,_⟩ := s.mix
  have ra := reads_from_same i (pow_ne_zero 2 hi) ha
  have w : Q.H ≫ₘ Segre.base k Q.m = a ≫ₘ Segre.base k s.n := by
    change Q.H ≫ₘ projectiveMap k Q.m = a ≫ₘ projectiveMap k s.n
    rw [← Q.eqH,ea,Category.assoc,← s.eq,← Category.assoc s.f,s.base]
  let m := pullback.lift Q.H a w
  have em : m ≫ₘ left k Q.m s.n = Q.H := pullback.lift_fst ..
  have en : m ≫ₘ right k Q.m s.n = a := pullback.lift_snd ..
  refine ⟨m,em,?_⟩
  have r := segre_read Q.index (Q.y ≫ₘ m) (v := crossRow Q.r s.v) (u := fun i => s.v i ^ 2)
    (by rw [Category.assoc,em]; exact Q.products) (by rw [Category.assoc,en]; exact ra)
  have ev : (fun l => crossRow Q.r s.v (Q.index.symm l).1 * s.v (Q.index.symm l).2 ^ 2) =
      nextRow s.v s.w ∘ Q.o := by
    funext l
    simp [index,crossRow,nextRow]
  rw [ev] at r
  exact r

theorem Square.compare (Q : Square s d) :
    ∃ (h : Q.A.Y ⟶ Q.B.Y) (l : Q.B.Y ⟶ projectiveSpace k Q.m),
      h ≫ₘ Q.f = Q.π ≫ₘ s.f ∧ Q.y ≫ₘ h = Q.z ∧ h ≫ₘ l = Q.H ∧
      l ≫ₘ projectiveMap k Q.m = Q.f ≫ₘ V.f ≫ₘ p := by
  obtain ⟨m,em,hr⟩ := Q.product_map
  let a := morphism k Q.m s.n Q.index
  have ea : a ≫ₘ projectiveMap k Q.t = left k Q.m s.n ≫ₘ projectiveMap k Q.m := overBase k _
  have w : (Q.π ≫ₘ s.f) ≫ₘ V.f ≫ₘ p = (m ≫ₘ a) ≫ₘ projectiveMap k Q.t := by
    rw [Category.assoc,← Category.assoc s.f,s.base,Q.eqH,Category.assoc,ea,← Category.assoc,em]
  have ex : Q.y ≫ₘ Q.π ≫ₘ s.f = Q.z ≫ₘ Q.f := by rw [← Category.assoc,Q.lift,s.point,Q.point]
  rw [Category.assoc] at hr
  obtain ⟨h,eh,eg,ey⟩ := factor_row Q.f Q.g Q.eq Q.closed Q.y Q.gy Q.z (Q.π ≫ₘ s.f) (m ≫ₘ a)
    w ex hr Q.row
  have := segre_closed k Q.index
  have ep : Q.z ≫ₘ Q.g = (Q.y ≫ₘ m) ≫ₘ a := by rw [← ey,Category.assoc,eg,Category.assoc]
  obtain ⟨b,eb,_⟩ := generic_factor a Q.g Q.z (IsLocalRing.closedPoint L) (Q.generic _) _ ep
  have hb : h ≫ₘ b = m := by rw [← cancel_mono a,Category.assoc,eb,eg]
  refine ⟨h,b ≫ₘ left k Q.m s.n,eh,ey,by rw [← Category.assoc,hb,em],?_⟩
  rw [Category.assoc,← ea,← Category.assoc,eb,← Q.eq]

theorem Square.detect (Q : Square s d) (i : Q.A.Y ⟶ Y) (f : Y ⟶ V.Y)
    (b : Y ⟶ projectiveSpace k s.n) (l : Y ⟶ projectiveSpace k Q.m)
    (eb : f ≫ₘ V.f ≫ₘ p = b ≫ₘ projectiveMap k s.n) (el : l ≫ₘ projectiveMap k Q.m = f ≫ₘ V.f ≫ₘ p)
    (ef : i ≫ₘ f = Q.π ≫ₘ s.f) (eg : i ≫ₘ b = Q.π ≫ₘ s.g) (eh : i ≫ₘ l = Q.H) :
    IsImmersion i := by
  let j := pullback.lift s.f s.g s.eq
  let a := pullback.lift f b eb
  have := s.closed
  have w : i ≫ₘ a = Q.π ≫ₘ j := by
    apply pullback.hom_ext <;> simp only [a,j,Category.assoc,pullback.lift_fst,pullback.lift_snd,ef,eg]
  let u := pullback.fst a j
  let v := pullback.snd a j
  let r := pullback.lift i Q.π w
  have ru : r ≫ₘ u = i := pullback.lift_fst ..
  have rv : r ≫ₘ v = Q.π := pullback.lift_snd ..
  have uf : u ≫ₘ f = v ≫ₘ s.f := by
    have h := pullback.condition_assoc (f := a) (g := j) (pullback.fst _ _)
    rw [show a ≫ₘ pullback.fst _ _ = f from pullback.lift_fst ..,
      show j ≫ₘ pullback.fst _ _ = s.f from pullback.lift_fst ..] at h
    exact h
  have et : v ≫ₘ D.f ≫ₘ p = (u ≫ₘ l) ≫ₘ projectiveMap k Q.m := by
    rw [Category.assoc u,el,← Category.assoc u,uf,Category.assoc,← Category.assoc s.f,s.base]
  let t := pullback.lift v (u ≫ₘ l) et
  have ht : r ≫ₘ t = pullback.lift Q.π Q.H Q.eqH := by
    apply pullback.hom_ext
    · rw [Category.assoc,show t ≫ₘ pullback.fst _ _ = v from pullback.lift_fst ..,rv,pullback.lift_fst]
    · rw [Category.assoc,show t ≫ₘ pullback.snd _ _ = u ≫ₘ l from pullback.lift_snd ..,
        ← Category.assoc,ru,eh,pullback.lift_snd]
  have : IsImmersion (r ≫ₘ t) := by rw [ht]; have := Q.graph; infer_instance
  have := IsImmersion.of_comp r t
  rw [← ru]
  infer_instance

theorem Square.upper_over (Q : Square s d) :
    ∃ (h : Q.A.Y ⟶ Q.B.Y) (e : h ≫ₘ Q.B.f ≫ₘ p = (Q.π ≫ₘ s.g) ≫ₘ projectiveMap k s.n),
      Q.y ≫ₘ h = Q.z ∧ h ≫ₘ Q.B.f = Q.A.f ∧ IsClosedImmersion (pullback.lift h (Q.π ≫ₘ s.g) e) := by
  obtain ⟨h,l,ef,ey,eh,el⟩ := Q.compare
  have ev : h ≫ₘ Q.B.f = Q.A.f := by rw [← Q.base,← Category.assoc,ef,Category.assoc,s.base,Q.overD]
  have e : h ≫ₘ Q.B.f ≫ₘ p = (Q.π ≫ₘ s.g) ≫ₘ projectiveMap k s.n := by
    rw [← Category.assoc,ev,← Q.overD,Category.assoc,Category.assoc Q.π s.g,← s.eq,
      ← Category.assoc s.f,s.base]
  have : IsProper (h ≫ₘ Q.B.f) := by rw [ev]; infer_instance
  have := IsProper.of_comp h Q.B.f
  refine ⟨h,e,ey,ev,graph_closed _ _ _ e ?_⟩
  let j := pullback.lift h (Q.π ≫ₘ s.g) e
  let a := pullback.fst (Q.B.f ≫ₘ p) (projectiveMap k s.n)
  let b := pullback.snd (Q.B.f ≫ₘ p) (projectiveMap k s.n)
  have ja : j ≫ₘ a = h := pullback.lift_fst ..
  refine Q.detect j (a ≫ₘ Q.f) b (a ≫ₘ l) ?_ ?_ (by rw [← Category.assoc,ja,ef])
    (pullback.lift_snd ..) (by rw [← Category.assoc,ja,eh])
  · rw [Category.assoc,← Category.assoc Q.f,Q.base]; exact pullback.condition
  · rw [Category.assoc,el,Category.assoc]

#print axioms Square.product_map
#print axioms Square.compare
#print axioms Square.detect
#print axioms Square.upper_over
end H4.LM.Corrected.Pencil.Diagonal
end
