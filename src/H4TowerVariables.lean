import H4TowerPresentation

/-! # 斉次座標環の変数を一つずつ零にする

多項式環上の階数二の表示で、指定変数を零としたときの核を計算する。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}

def omitVars (u : Finset (Fin 5)) : P K →ₐ[K] P K :=
  bind₁ (fun i => if i ∈ u then 0 else X i)

@[simp] theorem omit_X (u : Finset (Fin 5)) (i : Fin 5) :
    omitVars u (X i : P K) = if i ∈ u then 0 else X i := bind₁_X_right _ _

theorem omit_insert (u : Finset (Fin 5)) (i : Fin 5) (p : P K) :
    omitVars u (omitVars {i} p) = omitVars (insert i u) p := by
  have he : (omitVars (K:=K) u).comp (omitVars {i}) = omitVars (insert i u) := by
    ext j : 1
    by_cases h : j = i <;> simp [h]
  exact DFunLike.congr_fun he p

@[simp] theorem omit_empty (p : P K) : omitVars ∅ p = p := by
  have he : omitVars (K:=K) ∅ = AlgHom.id K _ := by ext i : 1; simp
  rw [he]; rfl

@[simp] theorem omit_all (p : P K) :
    omitVars Finset.univ p = C (constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [omitVars]
  | add p q hp hq => rw [map_add,hp,hq,map_add,map_add]
  | mul_X p i _ => simp

theorem omit_dvd (i : Fin 5) (p : P K) : X i ∣ p - omitVars {i} p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [omitVars]
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul,omit_X]
    by_cases h : j = i
    · simp [h]
    · rw [if_neg (show j ∉ ({i} : Finset _) by simpa using h),← sub_mul]
      exact dvd_mul_of_dvd_left hp _

abbrev xi (q : P K) (i : Fin 5) := algebraMap (P K) (A q) (X i)

def vanishes (q : P K) (I : Type) (u : Finset (Fin 5)) : Submodule (A q) (I → A q) where
  carrier := {x | ∀ j, omitVars u (x j).re = 0 ∧ omitVars u (x j).im = 0}
  zero_mem' := by intro j; simp
  add_mem' := by
    intro x y hx hy j
    simp [map_add,(hx j).1,(hx j).2,(hy j).1,(hy j).2]
  smul_mem' := by
    intro a x hx j
    simp [Pi.smul_apply,smul_eq_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      (hx j).1,(hx j).2]

theorem vanishes_empty {x : I → A q} (hx : x ∈ vanishes q I ∅) : x = 0 := by
  funext j
  obtain ⟨h₁,h₂⟩ := hx j
  rw [omit_empty] at h₁ h₂
  exact QuadraticAlgebra.ext h₁ h₂

theorem vanishes_mono {v : Finset (Fin 5)} (h : u ⊆ v) :
    vanishes q I u ≤ vanishes q I v := by
  have comp : (omitVars (K:=K) v).comp (omitVars u) = omitVars v := by
    ext j : 1
    by_cases hj : j ∈ u <;> simp [hj,show j ∈ u → j ∈ v from @h j]
  intro x hx j
  change omitVars v _ = 0 ∧ omitVars v _ = 0
  rw [←comp,AlgHom.comp_apply,AlgHom.comp_apply,(hx j).1,(hx j).2,map_zero]
  exact ⟨rfl,rfl⟩

theorem vanishes_xi (hi : i ∈ u) (x : I → A q) : xi q i • x ∈ vanishes q I u := by
  intro j
  simp [xi,QuadraticAlgebra.algebraMap_eq,Pi.smul_apply,smul_eq_mul,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hi]

theorem vanishes_cancel (hi : i ∉ u) {x : I → A q}
    (hx : xi q i • x ∈ vanishes q I u) : x ∈ vanishes q I u := by
  intro j
  simpa [xi,QuadraticAlgebra.algebraMap_eq,Pi.smul_apply,smul_eq_mul,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hi,MvPolynomial.X_ne_zero] using hx j

theorem vanishes_split {x : I → A q} (hx : x ∈ vanishes q I (insert i u)) :
    ∃ y : I → A q, x - xi q i • y ∈ vanishes q I u := by
  choose r hr using fun j => omit_dvd i (x j).re
  choose t ht using fun j => omit_dvd i (x j).im
  refine ⟨fun j => ⟨r j,t j⟩,fun j => ?_⟩
  simp only [xi,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,QuadraticAlgebra.algebraMap_eq,
    QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,zero_mul,mul_zero,add_zero,← hr,← ht,sub_sub_cancel,
    omit_insert]
  exact hx j

#print axioms vanishes_cancel
#print axioms vanishes_split
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
