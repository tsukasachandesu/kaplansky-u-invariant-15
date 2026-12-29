import H4TowerEightSpecialize

/-! # 零ファイバーを小さい二次曲面の円柱に移す
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag
open Kap15.H4Coordinates.Cuts
namespace H4.Tower.Eight
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E : Type} [Field F] [Field E] {A B : Type} [CommRing A] [CommRing B]

open Pencil Hyperbolic Polynomial
open scoped TensorProduct
variable {n : ℕ}
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {P : Witness F}

private theorem cyl_of_eq (s d c : F) (u v : Fin n → F)
    (hs : s = 0) (hd : d = c) (hv : u = v) :
    ∃ e : Slice s d u ≃+* (Model c v)[X], ∀ a, e (algebraMap F _ a) = C (algebraMap F _ a) := by
  subst s d u
  exact cylinder_slice c v

theorem at_zero (r c : F) (v : Fin n → F)
    (h : Generates (A:=(Model c v)[X]) P ((C (R:=Model c v)).comp (algebraMap F (Model c v)))) :
    let A := Slice (C r * X) (C c) (C ∘ v)
    Generates (A:=A ⧸ Ideal.span {algebraMap F[X] A X}) P ((Ideal.Quotient.mk (Ideal.span {algebraMap F[X] A X})).comp
      ((algebraMap F[X] A).comp C)) := by
  let A := Slice (C r * X) (C c) (C ∘ v)
  let σ := algebraMap F[X] A
  letI := (evalRingHom (0:F)).toAlgebra
  let t := algebraMap F[X] F
  have ht : t.comp C = RingHom.id F := by
    apply RingHom.ext
    intro a
    change eval 0 (C a) = a
    exact eval_C
  have htc (a : F) : t (C a) = a := DFunLike.congr_fun ht a
  have hx : t X = 0 := eval_X
  have surj : Function.Surjective t := fun a => ⟨C a,htc a⟩
  have eq : Ideal.span {σ X} = (RingHom.ker t).map σ := by
    change _ = (RingHom.ker (evalRingHom 0)).map σ
    rw [ker_evalRingHom,map_zero,sub_zero,Ideal.map_span,Set.image_singleton]
  have h0 := base_slice (C r * X) (C c) (C ∘ v) F
  have hv : t ∘ (C ∘ v) = v := funext fun i => htc _
  obtain ⟨e,he⟩ := h0
  obtain ⟨a,ha⟩ := cyl_of_eq (t (C r * X)) (t (C c)) c _ v
    (by rw [map_mul,hx,mul_zero]) (htc c) hv
  let g := tensor_quot (B:=F) A surj
  refine h.iso (((Ideal.quotEquivOfEq eq).trans g.toRingEquiv).trans (e.trans a)) ?_
  apply RingHom.ext
  intro x
  change a (e (g ((Ideal.quotEquivOfEq eq) (Ideal.Quotient.mk _ (σ (C x)))))) = C _
  rw [Ideal.quotEquivOfEq_mk]
  change a (e (g (algebraMap A _ (σ (C x))))) = _
  rw [g.commutes]
  change a (e (σ (C x) ⊗ₜ[F[X]] (1 : F))) = _
  rw [he,ha]
  exact congrArg (fun z => C (algebraMap F (Model c v) z)) (htc x)

#print axioms at_zero
end H4.Tower.Eight
end
