import H4ChowUFD
import H4SquareLocalization

/-!
# 一座標をパラメータにしたアフィン二次超曲面

X₀ を 1 と置いて消去し、次の一座標を係数環 F[T] に移す。
閉ファイバーで定数項が消える場合は斉次錐の一意分解性を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts.Pencil
open QuadricCycle.Chart
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {D F : Type} [CommRing D] [Field F] {n : ℕ}

def quad (c : D) (b : Fin n → D) : MvPolynomial (Fin n) D :=
  C c + ∑ i, C (b i) * X i ^ 2

abbrev Model (c : D) (b : Fin n → D) :=
  MvPolynomial (Fin n) D ⧸ Ideal.span {quad c b}

section Eliminate
variable (a : Fin (n+5) → F)

def dehomVars : Fin (n+5) → MvPolynomial (Fin (n+4)) F :=
  Fin.cons (α := fun _ => MvPolynomial (Fin (n+4)) F) 1 X

theorem dehom_eq :
    aeval (dehomVars (n := n) (F := F)) (eqn a) = quad (a 0) (tail a) := by
  rw [eqn,Fin.sum_univ_succ]
  simp [quad,tail,dehomVars,algebraMap_eq]

def remove : RingOf a firstForm →ₐ[F] Model (a 0) (tail a) := by
  let π := Ideal.Quotient.mkₐ F (Ideal.span {quad (a 0) (tail a)})
  refine Ideal.Quotient.liftₐ _ (π.comp (aeval dehomVars)) ?_
  change defining a firstForm ≤ RingHom.ker (π.comp (aeval dehomVars))
  rw [defining,Ideal.span_le]
  intro p hp
  change π (aeval (R := F) dehomVars p) = 0
  rcases hp with rfl | h
  · rw [dehom_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  · rw [Set.mem_singleton_iff.mp h,firstSlice,
      map_sub,aeval_X,map_one,show dehomVars 0 = (1 : MvPolynomial (Fin (n+4)) F) from
        Fin.cons_zero ..,sub_self,map_zero]

theorem zero_coord : coordinate a firstForm 0 = 1 := by
  have h : Ideal.Quotient.mk (defining a firstForm) (slice firstForm - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [firstSlice,map_sub,map_one,sub_eq_zero] at h
  exact h

def restore : Model (a 0) (tail a) →ₐ[F] RingOf a firstForm := by
  let y := coordinate a firstForm
  refine Ideal.Quotient.liftₐ _ (aeval (y ∘ Fin.succ)) ?_
  change Ideal.span {quad (a 0) (tail a)} ≤ RingHom.ker (aeval (R := F) (y ∘ Fin.succ))
  rw [Ideal.span_le,Set.singleton_subset_iff]
  change aeval (R := F) (y ∘ Fin.succ) (quad (a 0) (tail a)) = 0
  have h : Ideal.Quotient.mk (defining a firstForm) (eqn a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [eqn,Fin.sum_univ_succ] at h
  simp only [map_add,map_mul,map_sum,map_pow] at h
  change algebraMap F _ (a 0) * coordinate a firstForm 0 ^ 2 +
      ∑ i : Fin (n+4), algebraMap F _ (a i.succ) * y i.succ ^ 2 = 0 at h
  rw [zero_coord,one_pow,mul_one] at h
  simpa only [quad,map_add,map_mul,map_pow,map_sum,aeval_C,aeval_X,Function.comp_apply,tail] using h

def chartEquiv : RingOf a firstForm ≃ₐ[F] Model (a 0) (tail a) :=
  AlgEquiv.ofAlgHom (remove a) (restore a) (by
    apply Ideal.Quotient.algHom_ext
    ext i : 1
    change remove a (aeval (R := F) (coordinate a firstForm ∘ Fin.succ) (X i)) = _
    rw [aeval_X]
    change Ideal.Quotient.mkₐ F _ (aeval (R := F) dehomVars (X i.succ)) = _
    rw [aeval_X,dehomVars,Fin.cons_succ]
    rfl) (by
    apply Ideal.Quotient.algHom_ext
    ext i : 1
    change aeval (R := F) (coordinate a firstForm ∘ Fin.succ)
      (aeval (R := F) dehomVars (X i)) = coordinate a firstForm i
    rw [aeval_X,dehomVars]
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero,map_one,zero_coord]
    | succ i => rw [Fin.cons_succ,aeval_X]; rfl)
end Eliminate

theorem factorial [CharZero F] (c : F) (b : Fin (n+5) → F) (hb : ∀ i, b i ≠ 0) :
    IsDomain (Model c b) ∧ UniqueFactorizationMonoid (Model c b) := by
  by_cases e : c = 0
  · subst c
    have := chart_field b hb
    have := coneDomain b hb
    have := cone_factorial b hb
    unfold Model
    rw [show quad 0 b = eqn b by simp [quad,eqn]]
    exact ⟨inferInstanceAs (IsDomain (Cone b)),inferInstanceAs (UniqueFactorizationMonoid (Cone b))⟩
  let a := Fin.cons (α := fun _ => F) c b
  have ha : ∀ i, a i ≠ 0 := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [a]
    | succ i => simpa [a] using hb i
  obtain ⟨hd,hf⟩ := linear_slice a ha firstForm (first_lin a ha)
  have h : tail a = b := by ext i; simp [tail,a]
  have f := (chartEquiv a).symm
  rw [h,show a 0 = c from Fin.cons_zero ..] at f
  have := f.injective.isDomain f
  exact ⟨this,f.symm.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid hf⟩

def change (c : D) (b : Fin n → D) (E : Type) [CommRing E] [Algebra D E] :
    E ⊗[D] Model c b ≃ₐ[E] Model (algebraMap D E c) (algebraMap D E ∘ b) := by
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := D) E _ E (Ideal.span {quad c b})).trans
    (Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv D E) ?_)
  simp only [Ideal.map_span,Set.image_singleton]
  simp [quad,algebraTensorAlgEquiv_tmul]

def split (c : F) (b : Fin (n+1) → F) :
    Model c b ≃ₐ[F] Model (Polynomial.C c + Polynomial.C (b 0) * Polynomial.X ^ 2)
      (fun i : Fin n => Polynomial.C (b i.succ)) := by
  let e := (renameEquiv F (_root_.finSuccEquiv n)).trans (optionEquivRight F (Fin n))
  refine Ideal.quotientEquivAlg _ _ e ?_
  rw [Ideal.map_span,Set.image_singleton]
  conv_rhs => unfold quad; rw [Fin.sum_univ_succ]
  simp [e,quad,add_assoc]

#print axioms chartEquiv
#print axioms factorial
#print axioms change
#print axioms split
end Kap15.H4Coordinates.Cuts.Pencil
end
