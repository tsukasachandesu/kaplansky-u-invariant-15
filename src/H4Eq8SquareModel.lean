import H4Eq8Upper

/-! # A smooth model of the product-and-square image, in the same field -/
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

variable {p : P ⟶ Spec (.of k)} {V D A B : Source p} {v : Fin (n+1) → L}
    {w : Fin (n+1) → ℤ} {t : ℕ}

theorem closed_properties (V : Source p) (f : X ⟶ V.Y) (g : X ⟶ projectiveSpace k t)
    (e : f ≫ₘ V.f ≫ₘ p = g ≫ₘ projectiveMap k t) (hc : IsClosedImmersion (pullback.lift f g e)) :
    IsProper f ∧ QuasiProjective (f ≫ₘ V.f ≫ₘ p) := by
  let i := pullback.lift f g e
  let π := pullback.fst (V.f ≫ₘ p) (projectiveMap k t)
  have : IsProper π := MorphismProperty.pullback_fst (P := @IsProper) _ _ (projectiveMap_proper k t)
  have eq : i ≫ₘ π = f := pullback.lift_fst ..
  rw [← eq]
  obtain ⟨m,j,hj,ej⟩ := quasiProjective_product _ _ V.qp (H4.Work.FlagProbe.Plane.qp k t)
  exact ⟨inferInstance,m,i ≫ₘ j,inferInstance,by rw [Category.assoc,ej,Category.assoc]⟩

theorem Mixed.order (h : Mixed v w) : ∃ t, Nonempty (Fin (t+1) ≃ Pair w × Fin (n+1)) := by
  classical
  obtain ⟨i,_,_⟩ := h.next
  have : Nonempty (Pair w × Fin (n+1)) := ⟨i⟩
  have hp : 0 < Fintype.card (Pair w × Fin (n+1)) := Fintype.card_pos
  exact ⟨Fintype.card (Pair w × Fin (n+1))-1,⟨(Fintype.equivFinOfCardEq (by omega)).symm⟩⟩

variable [Algebra k L] {ρ : L →ₐ[k] L} {u : k}

theorem Reads.next_mixed (s : Scaled ρ v u w) (hu : u ≠ 0)
    (inj : Function.Injective fun j : ℤ => u ^ j) (mix : Mixed v w)
    (o : Fin (t+1) ≃ Pair w × Fin (n+1)) {y : Spec (.of L) ⟶ projectiveSpace k t}
    (read : Reads (nextRow v w ∘ o) y) :
    ∃ (b : Fin (t+1) → L) (u' : k) (w' : Fin (t+1) → ℤ), Reads b y ∧
      u' ≠ 0 ∧ (Function.Injective fun j : ℤ => u' ^ j) ∧ Scaled ρ b u' w' ∧ Mixed b w' := by
  obtain ⟨a,c,na,nc,ha⟩ := mix.next
  obtain ⟨i,rfl⟩ := o.surjective a
  obtain ⟨j,rfl⟩ := o.surjective c
  let q := nextRow v w ∘ o
  have hs : Scaled ρ q u (nextWeight w ∘ o) := fun l => s.next hu (o l)
  obtain ⟨u',w',ne,inj',act,m⟩ := hs.normalize hu inj (i := i) (j := j) na nc ha
  refine ⟨_,u',w',?_,ne,inj',act,m⟩
  intro l hl
  obtain ⟨nl,val⟩ := read l hl
  exact ⟨div_ne_zero nl na,fun r => (val r).trans (div_div_div_cancel_right₀ na _ _).symm⟩

variable [CharZero k]

/-- Smoothness comes from the two chart computations, not a finite-map degree formula. -/
theorem square_model (V : Source p) (x : Spec (.of L) ⟶ V.Y)
    (ex : x ≫ₘ V.f ≫ₘ p = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (fixed : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ x = x)
    (scale : Scaled ρ v u w) (hu : u ≠ 0) (inj : Function.Injective fun j : ℤ => u ^ j)
    (mix : Mixed v w) (up : Upper k x v w) (o : Fin (t+1) ≃ Pair w × Fin (n+1)) :
    ∃ (B : Source p) (f : B.Y ⟶ V.Y) (g : B.Y ⟶ projectiveSpace k t)
      (e : f ≫ₘ V.f ≫ₘ p = g ≫ₘ projectiveMap k t) (z : Spec (.of L) ⟶ B.Y),
      f ≫ₘ V.f = B.f ∧ IsClosedImmersion (pullback.lift f g e) ∧ z ≫ₘ f = x ∧
      (∀ s, z s = genericPoint B.Y) ∧ Reads (nextRow v w ∘ o) (z ≫ₘ g) := by
  obtain ⟨i,_,ne,_⟩ := mix.next
  obtain ⟨l,rfl⟩ := o.surjective i
  obtain ⟨X,f,g,e,z,ix,hc,ez,gz,row⟩ := row_closure (V.f ≫ₘ p) x (nextRow v w ∘ o) l ne
  obtain ⟨pr,qp⟩ := closed_properties V f g e hc
  have ex' : z ≫ₘ f ≫ₘ V.f ≫ₘ p = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [← Category.assoc,ez,ex]
  have fx : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ z ≫ₘ f = z ≫ₘ f := by rw [ez,fixed]
  have sm := quotient_smooth f g e hc z gz ex' o row fx scale hu inj (by rw [ez]; exact up)
  let B : Source p :=
    { Y := X
      f := f ≫ₘ V.f
      smooth := by rw [Category.assoc]; exact sm
      compact := by rw [Category.assoc]; infer_instance
      qp := by rw [Category.assoc]; exact qp }
  exact ⟨B,f,g,e,z,rfl,hc,ez,gz,row⟩

#print axioms closed_properties
#print axioms Mixed.order
#print axioms Reads.next_mixed
#print axioms square_model
end H4.LM.Corrected.Pencil.Diagonal
end
