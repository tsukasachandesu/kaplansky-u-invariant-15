import H4Eq8SplitRow
import H4Eq8SegreAction

/-! # Recovering the two factors of the product-and-square row -/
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
variable {t : ℕ}

theorem segre_read (e : Idx m × Idx n ≃ Idx t) (z : Spec (.of L) ⟶ Segre.pair k m n)
    {v : Idx m → L} {u : Idx n → L} (ha : Reads v (z ≫ₘ left k m n))
    (hb : Reads u (z ≫ₘ right k m n)) :
    Reads (fun l => v (e.symm l).1 * u (e.symm l).2) (z ≫ₘ morphism k m n e) := by
  obtain ⟨i,a,ea⟩ := point_chart (z ≫ₘ left k m n)
  obtain ⟨j,b,eb⟩ := point_chart (z ≫ₘ right k m n)
  rw [ea] at ha
  rw [eb] at hb
  obtain ⟨hi,va⟩ := Reads.coord a ha
  obtain ⟨hj,vb⟩ := Reads.coord b hb
  rw [matrix_at e z _ rfl a b ea eb]
  refine reads_from_chart _ (by simpa only [Equiv.symm_apply_apply] using mul_ne_zero hi hj) ?_
  intro l
  obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective l
  simp only [matrix,coord_make,Equiv.symm_apply_apply,map_mul,va,vb,mul_div_mul_comm]

theorem segre_closed (k : Type) [Field k] (e : Idx m × Idx n ≃ Idx t) :
    IsClosedImmersion (morphism k m n e) := by
  have : IsProper (base k m) := properProjectiveMap k m
  have : IsProper (base k n) := properProjectiveMap k n
  have : IsProper (base k t) := properProjectiveMap k t
  have : IsProper (morphism k m n e ≫ₘ base k t) := by rw [overBase]; infer_instance
  have := IsProper.of_comp (morphism k m n e) (base k t)
  have := Segre.immersion k e
  exact IsClosedImmersion.of_isPreimmersion _ (morphism k m n e).isClosedMap.isClosed_range

theorem square_row (a : X ⟶ projectiveSpace k n) (x : Spec (.of L) ⟶ X)
    {v : Idx n → L} (h : Reads v (x ≫ₘ a)) :
    ∃ b : X ⟶ projectiveSpace k n, b ≫ₘ projectiveMap k n = a ≫ₘ projectiveMap k n ∧
      Homogeneous.Same (scalarRow (fun i => v i ^ 2)) (std (x ≫ₘ b)) := by
  let s : Family X n := fun l z => std a l z * std a l z
  have gen : Spans s := by
    intro z
    obtain ⟨i,hi⟩ := std_spans a z
    exact ⟨i,hi.mul hi⟩
  obtain ⟨b,⟨eb,hb⟩,-⟩ := classify (a ≫ₘ projectiveMap k n)
    (fun i => section_tensor (std_regular a i) (std_regular a i)) gen
  refine ⟨b,eb,Homogeneous.Same.trans ?_ (by rw [← std_read]; exact hb.base x :
    Homogeneous.Same (Homogeneous.read x s) (std (x ≫ₘ b)))⟩
  have e := h.same
  rw [← std_read] at e
  intro t
  obtain ⟨u,hu⟩ := e t
  refine ⟨u*u,fun i => ?_⟩
  have vs : scalarRow (fun l => v l ^ 2) i t = scalarRow v i t * scalarRow v i t := by
    simp only [scalarRow,Homogeneous.row,pow_two,map_mul]
  rw [vs,hu,mul_mul_mul_comm,Units.val_mul]
  exact congrArg (_ * ·) (map_mul (x.stalkMap t).hom _ _).symm

theorem reads_from_same {v : Idx n → L} {b : Spec (.of L) ⟶ projectiveSpace k n}
    (i : Idx n) (hi : v i ≠ 0) (h : Homogeneous.Same (scalarRow v) (std b)) : Reads v b := by
  obtain ⟨g,eg,hg,q⟩ := row_point (b ≫ₘ projectiveMap k n) (fun l => v l / v i) (div_self hi)
  have hr : Reads v g := by
    intro j hj
    obtain ⟨ne,eq⟩ := ratio_change g i j hg hj
    refine ⟨fun w => ne ((q j).trans (by rw [w,zero_div])),fun l => ?_⟩
    exact (eq l).trans ((congrArg₂ (· / ·) (q l) (q j)).trans (div_div_div_cancel_right₀ hi _ _))
  rw [Homogeneous.hom_ext eg.symm (h.symm.trans hr.same)]
  exact hr

theorem factor_row [IsIntegral X] {a : S ⟶ Spec (.of k)} (f : Y ⟶ S)
    (g : Y ⟶ projectiveSpace k n) (e : f ≫ₘ a = g ≫ₘ projectiveMap k n)
    (hc : IsClosedImmersion (pullback.lift f g e))
    (x : Spec (.of L) ⟶ X) (hx : ∀ t, x t = genericPoint X) (y : Spec (.of L) ⟶ Y)
    (l : X ⟶ S) (r : X ⟶ projectiveSpace k n) (er : l ≫ₘ a = r ≫ₘ projectiveMap k n)
    (el : x ≫ₘ l = y ≫ₘ f) {v : Idx n → L} (hr : Reads v (x ≫ₘ r)) (hg : Reads v (y ≫ₘ g)) :
    ∃ j : X ⟶ Y, j ≫ₘ f = l ∧ j ≫ₘ g = r ∧ x ≫ₘ j = y := by
  have ew : x ≫ₘ r = y ≫ₘ g := Homogeneous.hom_ext (by
    rw [Category.assoc,← er,← Category.assoc,el,Category.assoc,e,Category.assoc])
      (hr.same.symm.trans hg.same)
  let u := pullback.lift f g e
  let z := pullback.lift l r er
  have eq : x ≫ₘ z = y ≫ₘ u := by
    apply pullback.hom_ext <;> simp only [u,z,Category.assoc,pullback.lift_fst,pullback.lift_snd,el,ew]
  obtain ⟨j,ej,hj⟩ := generic_factor u z x (IsLocalRing.closedPoint L) (hx _) y eq
  refine ⟨j,?_,?_,hj⟩
  · rw [← show u ≫ₘ pullback.fst _ _ = f from pullback.lift_fst ..,← Category.assoc,ej]
    exact pullback.lift_fst ..
  · rw [← show u ≫ₘ pullback.snd _ _ = g from pullback.lift_snd ..,← Category.assoc,ej]
    exact pullback.lift_snd ..

#print axioms segre_read
#print axioms segre_closed
#print axioms square_row
#print axioms reads_from_same
#print axioms factor_row
end H4.LM.Corrected.Pencil.Diagonal
end
