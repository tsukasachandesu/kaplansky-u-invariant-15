import H4TowerRead

/-! # 零番目の変数を 1 に戻す

斉次な二次式 q に対する T²=q の加群の特殊化を座標で扱う。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {N : Submodule (A q) (I → A q)} {w : I → ℕ} {x : I → A q} {n : ℤ}


abbrev B (K : Type) [Field K] := MvPolynomial (Fin 4) K

def dehom : P K →ₐ[K] B K := bind₁ (Fin.cons (α:=fun _ => B K) 1 X)

abbrev R (q : P K) := QuadraticAlgebra (B K) (dehom q) 0

@[simp] theorem dehom_zero : dehom (X 0 : P K) = 1 := by simp [dehom]
@[simp] theorem dehom_succ (i : Fin 4) : dehom (X i.succ : P K) = X i := by simp [dehom]
@[simp] theorem dehom_C (a : K) : dehom (C a : P K) = C a := bind₁_C_right _ _

theorem dehom_up (p : B K) : dehom (rename Fin.succ p) = p := by
  have e : dehom.comp (rename Fin.succ) = AlgHom.id K (B K) := by ext i : 1; simp
  exact DFunLike.congr_fun e p

theorem dehom_dvd (p : P K) : X 0 - 1 ∣ p - rename Fin.succ (dehom p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul,map_mul]
    cases j using Fin.cases with
    | zero =>
      rw [dehom_zero,map_one,mul_one,show p * X 0 - rename Fin.succ (dehom p) =
        p * (X 0 - 1) + (p - rename Fin.succ (dehom p)) by ring]
      exact dvd_add (dvd_mul_left _ _) hp
    | succ j =>
      rw [dehom_succ,rename_X,←sub_mul]
      exact dvd_mul_of_dvd_left hp _

def specialize (q : P K) : A q →+* R q where
  toFun z := ⟨dehom z.re,dehom z.im⟩
  map_one' := QuadraticAlgebra.ext (map_one dehom) (map_zero dehom)
  map_mul' a b := by
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp] theorem specialize_xi_zero (q : P K) : specialize q (xi q 0) = 1 := by
  apply QuadraticAlgebra.ext <;> simp [specialize,xi,QuadraticAlgebra.algebraMap_eq] <;> rfl

instance special_surjective (q : P K) : RingHomSurjective (specialize q) := by
  refine ⟨fun z => ⟨⟨rename Fin.succ z.re,rename Fin.succ z.im⟩,?_⟩⟩
  exact QuadraticAlgebra.ext (dehom_up _) (dehom_up _)

def atOne (q : P K) (I : Type) : (I → A q) →ₛₗ[specialize q] (I → R q) where
  toFun x i := specialize q (x i)
  map_add' x y := funext fun i => map_add _ _ _
  map_smul' r x := funext fun i => map_mul _ _ _

@[simp] theorem atOne_apply (x : I → A q) (j : I) :
    atOne q I x j = specialize q (x j) := rfl

theorem atOne_surj (q : P K) (I : Type) : Function.Surjective (atOne q I) := by
  intro v
  choose x hx using fun j => (special_surjective q).is_surjective (v j)
  exact ⟨x,funext hx⟩

theorem atOne_zero (x : I → A q) :
    atOne q I x = 0 ↔ ∃ y, x = (xi q 0 - 1) • y := by
  constructor
  · intro hx
    have hr (i) : X 0 - 1 ∣ (x i).re := by
      have h : dehom (x i).re = 0 := congrArg QuadraticAlgebra.re (congrFun hx i)
      simpa only [h,map_zero,sub_zero] using dehom_dvd (x i).re
    have hi (i) : X 0 - 1 ∣ (x i).im := by
      have h : dehom (x i).im = 0 := congrArg QuadraticAlgebra.im (congrFun hx i)
      simpa only [h,map_zero,sub_zero] using dehom_dvd (x i).im
    choose r er using hr
    choose s es using hi
    refine ⟨fun i => ⟨r i,s i⟩,funext fun i => ?_⟩
    rw [sub_smul,one_smul]
    apply QuadraticAlgebra.ext
    · rw [Pi.sub_apply,QuadraticAlgebra.re_sub,xi_re,er,sub_mul,one_mul]
    · rw [Pi.sub_apply,QuadraticAlgebra.im_sub,xi_im,es,sub_mul,one_mul]
  · rintro ⟨y,rfl⟩
    rw [map_smulₛₗ,map_sub,specialize_xi_zero,map_one,sub_self,zero_smul]

#print axioms special_surjective
#print axioms atOne_zero
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
