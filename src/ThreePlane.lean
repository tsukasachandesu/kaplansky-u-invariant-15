import GraphReduction
import FullFrame

/-!
# A large graph gives a three-dimensional totally isotropic subspace

If the reduction of the graph projects to an isotropic subspace on
the left and its kernel projects to an isotropic subspace on the right,
one side has dimension at least three as soon as the graph has rank five.
-/

namespace Kap15.Subform
open Module
variable {m n : ℕ}

section Orthogonal
variable {R : Type*} [CommRing R]

theorem B_combine (a : Fin n → R) (U : Fin m → Fin n → R) (x : Fin m → R)
    (y : Fin n → R) : B a y (combine U x) = ∑ i, x i * B a y (U i) := by
  simp only [B,combine_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Gram.combine_B {a : Fin n → R} {u : Fin m → Fin n → R} {b : Fin m → R}
    (hg : Gram a u b) (x : Fin m → R) (i : Fin m) :
    B a (u i) (combine u x) = x i * b i := by
  rw [B_combine]
  simp [hg _ _]

theorem Gram.combine_Q {a : Fin n → R} {u : Fin m → Fin n → R} {b : Fin m → R}
    (hg : Gram a u b) (x : Fin m → R) : Q a (combine u x) = Q b x := by
  rw [← Bself,B_combine]
  exact Finset.sum_congr rfl fun i _ => by rw [Bsym,hg.combine_B]; ring

end Orthogonal

section Three
variable {K : Type} [Field K] {a : Fin n → K}

/-- Three independent vectors spanning a totally isotropic subspace. -/
def Three (a : Fin n → K) : Prop :=
  ∃ w : Fin 3 → Fin n → K, LinearIndependent K w ∧ ∀ i j, B a (w i) (w j) = 0

theorem Gram.combine_injective {u : Fin m → Fin n → K} {b : Fin m → K}
    (hg : Gram a u b) (hb : ∀ i, b i ≠ 0) : Function.Injective (combine u) := by
  intro x y h
  funext i
  apply mul_right_cancel₀ (hb i)
  rw [← hg.combine_B,← hg.combine_B,h]

theorem Q_scale (a : Fin n → K) (r : K) (x : Fin n → K) :
    Q (fun i => r*a i) x = r * Q a x := by simp [Q,Finset.mul_sum,mul_assoc]

theorem Gram.three_of_scale {u : Fin m → Fin n → K} {b : Fin m → K} {r : K}
    (hg : Gram a u (fun i => r*b i)) (hb : ∀ i, b i ≠ 0) (hr : r ≠ 0)
    (h : Three b) : Three a := by
  obtain ⟨w,hw,ho⟩ := h
  have hi := hg.combine_injective (fun i => mul_ne_zero hr (hb i))
  refine ⟨fun i => combine u (w i),hw.map' _ (LinearMap.ker_eq_bot.mpr hi),?_⟩
  intro i j
  rw [B_combine]
  have he : (∑ k, w j k * B a (combine u (w i)) (u k)) = r*B b (w i) (w j) := by
    simp only [B,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum]
    change w j k * B a (combine u (w i)) (u k) = _
    rw [Bsym,hg.combine_B]
    ring
  rw [he,ho,mul_zero]

variable [NeZero (2 : K)]

theorem three_of_rk {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (g : W →ₗ[K] (Fin n → K)) (hi : Function.Injective g)
    (h : ∀ x, Q a (g x) = 0) (hr : 3 ≤ finrank K W) : Three a := by
  let e : Fin 3 ↪ Fin (finrank K W) := Fin.castLEEmb hr
  let w := fun i => (finBasis K W) (e i)
  have hw : LinearIndependent K w := (finBasis K W).linearIndependent.comp e e.injective
  refine ⟨fun i => g (w i),hw.map' _ (LinearMap.ker_eq_bot.mpr hi),?_⟩
  intro i j
  have he := h (w i - w j)
  rw [map_sub] at he
  have hq : Q a (fun l => 1*g (w i) l - 1*g (w j) l) = 0 := by simpa [Pi.sub_def] using he
  rw [Qline,h,h] at hq
  apply mul_left_cancel₀ (NeZero.ne (2 : K))
  linear_combination -hq

theorem three_graph {b : Fin m → K} (hm : 5 ≤ m)
    (u : (Fin m → K) →ₗ[K] (Fin n → K)) (v : (Fin m → K) →ₗ[K] (Fin m → K))
    (hi : ∀ x, u x = 0 → v x = 0 → x = 0) (hu : ∀ x, Q a (u x) = 0)
    (hv : ∀ x, u x = 0 → Q b (v x) = 0) : Three a ∨ Three b := by
  by_cases hr : 3 ≤ finrank K (LinearMap.range u)
  · left
    refine three_of_rk (LinearMap.range u).subtype (Submodule.subtype_injective _) ?_ hr
    rintro ⟨_,x,rfl⟩
    exact hu x
  right
  have hd := u.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  refine three_of_rk (v.comp (LinearMap.ker u).subtype) ?_ (fun x => hv x x.property) (by omega)
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  exact Subtype.ext (hi x x.property hx)

end Three
end Kap15.Subform
