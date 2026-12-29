import LineRank
import Weighted

/-!
# Two equations eliminate two coordinates

Given a nonzero vector u in a nonsingular diagonal quadratic space, a
vector v of prescribed norm orthogonal to u has at most n-2 independent
parameters over u. The two eliminated coordinates can be chosen even
when u is isotropic.
-/

namespace Kap15.Line
open Subform Cardinal
variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem pool_eliminate {s : Set L} {x y A B a b : L}
    (ha : a ∈ pool F s) (hb : b ∈ pool F s)
    (hA : A ∈ pool F s) (hB : B ∈ pool F s) (hA₀ : A ≠ 0)
    (hD : a*B^2+b*A^2 ≠ 0)
    (hS : A*x+B*y ∈ pool F s) (hT : a*x^2+b*y^2 ∈ pool F s) :
    x ∈ pool F s ∧ y ∈ pool F s := by
  let S := A*x+B*y
  let T := a*x^2+b*y^2
  let D := a*B^2+b*A^2
  have hDm : D ∈ pool F s := add_mem (mul_mem ha (pow_mem hB _)) (mul_mem hb (pow_mem hA _))
  have hq : D*y-a*B*S ∈ pool F s := by
    apply pool_root
    rw [show (D*y-a*B*S)^2 = D*(A^2*T-a*S^2) + (a*B*S)^2 by unfold D S T;ring]
    exact add_mem (mul_mem hDm (sub_mem (mul_mem (pow_mem hA _) hT) (mul_mem ha (pow_mem hS _))))
      (pow_mem (mul_mem (mul_mem ha hB) hS) _)
  have hy : y ∈ pool F s := by
    have hdy : D*y ∈ pool F s := by
      simpa using add_mem hq (show a*B*S ∈ pool F s from mul_mem (mul_mem ha hB) hS)
    simpa only [mul_div_cancel_left₀ _ (show D ≠ 0 from hD)] using div_mem hdy hDm
  refine ⟨?_,hy⟩
  have hax : A*x ∈ pool F s := by simpa using sub_mem hS (mul_mem hB hy)
  simpa only [mul_div_cancel_left₀ _ hA₀] using div_mem hax hA

theorem noncancelling [NeZero (2 : L)] {b u : Fin 15 → L}
    (hb : ∀ i, b i ≠ 0) (hu : u ≠ 0) :
    ∃ i j, i ≠ j ∧ u i ≠ 0 ∧ b i * u i ^ 2 + b j * u j ^ 2 ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  let w := fun k => b k * u k ^ 2
  have hw : w i ≠ 0 := mul_ne_zero (hb i) (pow_ne_zero _ hi)
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 15, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    by_cases h : i = 0
    · subst i; exact ⟨1,2,by decide⟩
    by_cases h' : i = 1
    · subst i;exact ⟨0,2,by decide⟩
    exact ⟨0,1,h,h',by decide⟩
  by_contra! hh
  have h₁ : w i + w j = 0 := hh i j hij hi
  have h₂ : w i + w k = 0 := hh i k hik hi
  have hj : u j ≠ 0 := by
    intro he
    exact hw (by simpa [w,he] using h₁)
  have h₃ : w j + w k = 0 := hh j k hjk hj
  exact mul_ne_zero (NeZero.ne (2 : L)) hw (by linear_combination h₁ + h₂ - h₃)

theorem omit_two [NeZero (2 : L)] (b : Fin 15 → F) (hb : ∀ i, b i ≠ 0)
    {u v : Fin 15 → L} (hu : u ≠ 0)
    (ho : B (fun i => algebraMap F L (b i)) u v = 0)
    {c : F} (hv : Q (fun i => algebraMap F L (b i)) v = algebraMap F L c) :
    ∃ t : Finset (Fin 15), t.card = 13 ∧
      Set.range v ⊆ pool F (Set.range u ∪ (v '' (t : Set (Fin 15)))) := by
  let a := fun i => algebraMap F L (b i)
  have ha (i) : a i ≠ 0 := (map_ne_zero _).mpr (hb i)
  obtain ⟨i,j,hij,hui,hn⟩ := noncancelling ha hu
  let t := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  refine ⟨t,?_,?_⟩
  · unfold t
    rw [Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  let s := Set.range u ∪ (v '' (t : Set (Fin 15)))
  have hm (k) : u k ∈ pool F s := in_pool F s (Or.inl ⟨k,rfl⟩)
  have hav (k) : a k ∈ pool F s := pool_const F s (b k)
  have hm' (k) (hk : k ∈ t) : v k ∈ pool F s := in_pool F s (Or.inr ⟨k,hk,rfl⟩)
  have hS : (a i*u i)*v i + (a j*u j)*v j ∈ pool F s := by
    have hsum : ∑ k ∈ t, a k*u k*v k ∈ pool F s :=
      sum_mem fun k hk => mul_mem (mul_mem (hav k) (hm k)) (hm' k hk)
    rw [show (a i*u i)*v i + (a j*u j)*v j =
      -(∑ k ∈ t, a k*u k*v k) by
        unfold t
        rw [Finset.sum_erase_eq_sub hj,Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        change _ = -((B a u v - _) - _)
        rw [show B a u v = 0 from ho];ring]
    exact neg_mem hsum
  have hT : a i*v i^2 + a j*v j^2 ∈ pool F s := by
    have hsum : ∑ k ∈ t, a k*v k^2 ∈ pool F s :=
      sum_mem fun k hk => mul_mem (hav k) (pow_mem (hm' k hk) _)
    rw [show a i*v i^2 + a j*v j^2 =
      algebraMap F L c - ∑ k ∈ t, a k*v k^2 by
        unfold t
        rw [Finset.sum_erase_eq_sub hj,Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        change _ = _ - ((Q a v - _) - _)
        rw [show Q a v = _ from hv];ring]
    exact sub_mem (pool_const F s c) hsum
  have hD : a i*(a j*u j)^2 + a j*(a i*u i)^2 ≠ 0 := by
    rw [show a i*(a j*u j)^2+a j*(a i*u i)^2 =
      a i*a j*(a i*u i^2+a j*u j^2) by ring]
    exact mul_ne_zero (mul_ne_zero (ha i) (ha j)) hn
  obtain ⟨hvi,hvj⟩ := pool_eliminate (hav i) (hav j) (mul_mem (hav i) (hm i))
    (mul_mem (hav j) (hm j)) (mul_ne_zero (ha i) hui) hD hS hT
  rintro _ ⟨k,rfl⟩
  by_cases hi : k = i
  · exact hi.symm ▸ hvi
  by_cases hk : k = j
  · exact hk.symm ▸ hvj
  exact hm' k (by simp [t,hi,hk])

end Kap15.Line
