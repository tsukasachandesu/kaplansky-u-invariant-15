import FormerRoot
import BinaryBasis

/-!
# Adjoining the discriminant after an arbitrary quadratic extension

The argument first models the given extension by a square root. Each
quadratic step costs at most one in the exponent of the index.
-/
noncomputable section
namespace Kap15
open Module Index
open scoped TensorProduct
variable {E K : Type} [Field E] [Field K] [NeZero (2:E)]

set_option maxHeartbeats 850000 in
theorem IndexBound.quadratic {A : Type} [Ring A] [Algebra E A] {h g : ℕ}
    (hi : IndexBound E h A) (hc : ScalarCenter E A) (hg : g < h)
    (d : E) [hs : Fact (∀ t : E, t^2 ≠ d+0*t)] :
    TensorBound E (QuadraticAlgebra E d 0) g A := by
  let Q := QuadraticAlgebra E d 0
  induction hi with
  | @division B _ _ _ _ _ n hn hr =>
    rcases quad_tensor_div_or_m2 (B:=B) (by omega : 1 ≤ n) hr hc d hs.out with
      hd|⟨D,_,_,_,_,_,hD,⟨e⟩⟩
    · have hq : finrank Q (Q ⊗[E] B) = 4^n := by rw [finrank_baseChange,hr]
      have : Nontrivial (Q ⊗[E] B) := Module.nontrivial_of_finrank_pos (R:=Q)
        (by rw [hq];positivity)
      exact .division (by omega : g ≤ n) hq
    · exact .equiv e (.matrix (.division (by omega : g ≤ n-1) hD))
  | @matrix B _ _ _ ih =>
    exact .equiv (matrixTensorEquiv E Q B) (.matrix (ih hc.of_matrix))
  | equiv e _ ih =>
    exact .equiv (extendEquiv Q e) (ih (hc.transfer e))

theorem root_of_bound {a : Fin 15 → E} {g h : ℕ} (ha : ∀ i, a i ≠ 0)
    (hi : IndexBound E h (EvenAlg a)) (hg : g < h) (d : E) :
    ∃ (L : Type) (_ : Field L) (f : E →+* L),
      IsSquare (f d) ∧ IndexBound L g (EvenAlg (f ∘ a)) := by
  by_cases hs : ∀ r : E, r^2 ≠ d + 0*r
  · have : Fact (∀ r : E, r^2 ≠ d + 0*r) := ⟨hs⟩
    let L := QuadraticAlgebra E d 0
    refine ⟨L,inferInstance,algebraMap E L,⟨QuadraticAlgebra.omega,?_⟩,?_⟩
    · simpa using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap
        (a:=d) (b:=(0:E))).symm
    · have hc : ScalarCenter E (EvenAlg a) := (cliffordEven_finrank_and_center (n:=7) a ha).2.2
      exact .equiv (cliffordEvenBaseChange a) (hi.quadratic hc hg d)
  · push Not at hs
    obtain ⟨r,hr⟩ := hs
    exact ⟨E,inferInstance,RingHom.id E,⟨r,by simpa [sq] using hr.symm⟩,hi.weaken hg.le⟩

variable [Algebra E K] [FiniteDimensional E K]

theorem quadratic_model (hr : finrank E K = 2) :
    ∃ d : E, Nonempty (QuadraticAlgebra E d 0 ≃ₐ[E] K) := by
  obtain ⟨d,t,_,ht,ht'⟩ := Binary.generator hr
  let u : QuadraticAlgebra E d 0 →ₐ[E] K := QuadraticAlgebra.lift
    ⟨t,by rw [zero_smul,add_zero,Algebra.smul_def,mul_one,←pow_two,ht]⟩
  have hs : Function.Surjective u := by
    intro x
    obtain ⟨a,b,he⟩ := Binary.coords hr ht' x
    refine ⟨⟨a,b⟩,?_⟩
    change a • (1:K) + b • t = x
    rw [Algebra.smul_def,Algebra.smul_def,mul_one,←he]
  have hi : Function.Injective u.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [QuadraticAlgebra.finrank_eq_two,hr])).mpr hs
  exact ⟨d,⟨AlgEquiv.ofBijective u ⟨hi,hs⟩⟩⟩

omit [NeZero (2:E)] in
theorem root_after_two [CharZero E] {a : Fin 15 → E} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) (hr : finrank E K = 2) (δ : E) :
    ∃ (L : Type) (_ : Field L) (f : K →+* L), IsSquare (f (algebraMap E K δ)) ∧
      IndexBound L 5 (EvenAlg (f ∘ algebraMap E K ∘ a)) := by
  obtain ⟨d,⟨e⟩⟩ := quadratic_model hr
  obtain ⟨M,_,j,t,ht,hi⟩ := root_at_division ha hd d
  let : Algebra E M := j.toAlgebra
  have : CharZero M := charZero_of_injective_ringHom j.injective
  let r : QuadraticAlgebra E d 0 →ₐ[E] M := QuadraticAlgebra.lift
    ⟨t,by rw [zero_smul,add_zero,Algebra.smul_def,mul_one,←pow_two]; exact ht⟩
  let l : K →ₐ[E] M := r.comp e.symm.toAlgHom
  obtain ⟨L,_,k,hs,hb⟩ := root_of_bound (a:=j ∘ a)
    (fun i => (map_ne_zero j).mpr (ha i)) hi (by decide : 5 < 6) (j δ)
  let f := k.comp l.toRingHom
  have hf (x) : f (algebraMap E K x) = k (j x) := congrArg k (l.commutes x)
  refine ⟨L,inferInstance,f,by rw [hf];exact hs,?_⟩
  rw [show f ∘ algebraMap E K ∘ a = k ∘ j ∘ a from funext fun i => hf (a i)]
  exact hb

#print axioms root_after_two
end Kap15
