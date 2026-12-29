import H4EulerPairs
import H4EulerFormula

/-!
# 基底変換と射影公式による二次項の積分
-/
noncomputable section
open H4.LM H4.Work.T06
open scoped IsMulCommutative
namespace H4.Stacks433.EulerGeometry
set_option maxHeartbeats 1700000

section
variable {R S : Type} [Ring R] [Ring S]

theorem map_evalPowers (φ : R →+* S) (r : ℕ) (a : ℕ → R) (l : List ℕ) (j : ℕ) :
    φ (evalPowers r a l j) = evalPowers r (φ ∘ a) l j := by
  induction l generalizing j with
  | nil =>
    rw [evalPowers,evalPowers]
    split <;> simp [Function.comp_apply]
  | cons n ns ih =>
    rw [evalPowers,evalPowers,map_sum]
    simp only [map_nsmul,map_mul,ih,Function.comp_apply]

theorem map_pairSum (φ : R →+* S) (r : ℕ) (a : ℕ → R) :
    φ (pairSum r a) = pairSum r (φ ∘ a) := by
  simp only [pairSum,map_add,map_sub,map_mul,map_ofNat,map_evalPowers]

theorem pair_divides (a : ℕ → R) (ha : a 0 = 1)
    (aa : ∀ i j, Commute (a i) (a j)) (r : ℕ) (hr : 0 < r) :
    ∃ d : R, pairSum r a = 4 * d := by
  have := generated_comm a a aa aa aa
  let φ := (generated a a).subtype
  obtain ⟨d,e⟩ := pair_multiple (genLeft a a) (Subtype.ext ha) r hr
  have h := congrArg φ e
  rw [map_pairSum,map_mul,map_ofNat] at h
  exact ⟨φ d,h⟩

def successive (b : ℕ → R) : List ℕ → R
  | [] => 1
  | n::ns => successive b ns * b n

end

section
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

theorem apply_sum (t : Finset ℕ) (b : ℕ → AddMonoid.End G) (y : G) :
    (∑ i ∈ t, b i) y = ∑ i ∈ t, b i y := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    rfl

variable (r : ℕ) (a : ℕ → AddMonoid.End G) (b : ℕ → AddMonoid.End H)
    (h : AddMonoid.End H) (u : G →+ H) (f : H →+ G)
    (move : ∀ i y, u (a i y) = b i (u y))
    (hc : ∀ i, Commute h (b i))
    (push : ∀ j y, f ((h^j) (u y)) = if r ≤ j then a (j-r) y else 0)

include move hc in
theorem apply_twisted (n j : ℕ) (y : G) :
    twisted r h b n (((-h)^j) (u y)) =
      ∑ i ∈ Finset.range (n+1), (r+n).choose (n-i) •
        (((-h)^(j+(n-i))) (u (a i y))) := by
  rw [twisted,apply_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : b i (((-h)^j) (u y)) = ((-h)^j) (b i (u y)) :=
    DFunLike.congr_fun ((hc i).neg_left.symm.pow_right j).eq _
  rw [move,add_comm j,pow_add]
  exact congrArg ((r+n).choose (n-i) • ·) (congrArg ((-h)^(n-i)) e)

include move hc push in
theorem eval_successive (l : List ℕ) (j : ℕ) (y : G) :
    f (successive (twisted r h b) l (((-h)^j) (u y))) = evalPowers r a l j y := by
  induction l generalizing j y with
  | nil =>
    rw [successive,AddMonoid.End.one_apply,evalPowers,neg_pow]
    change f (((-1 : AddMonoid.End H)^j) ((h^j) (u y))) = _
    have neg (i : ℕ) (z : H) :
        f (((-1 : AddMonoid.End H)^i) z) = ((-1 : AddMonoid.End G)^i) (f z) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ',pow_succ']
        exact (map_neg f _).trans (congrArg Neg.neg ih)
    rw [neg,push]
    split
    · rfl
    · rw [map_zero]; rfl
  | cons n ns ih =>
    rw [successive,evalPowers,apply_sum]
    change f (successive (twisted r h b) ns (twisted r h b n (((-h)^j) (u y)))) = _
    rw [apply_twisted r a b h u move hc,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_nsmul,map_nsmul,ih]
    rfl

theorem pair_expansion {R : Type} [Ring R] (s : ℕ → R) :
    Todd.pairCubes s =
      successive s [2,2,2] - 3 * successive s [3,2,1] + 3 * successive s [3,3] +
        3 * successive s [4,1,1] - 3 * successive s [4,2] - 3 * successive s [5,1] +
        3 * successive s [6] := by
  simp only [Todd.pairCubes,successive,one_mul,pow_succ,pow_zero,mul_assoc]

include move hc push in
theorem sum_action (y : G) :
    f (Todd.pairCubes (twisted r h b) (u y)) = pairSum r a y := by
  have e (l : List ℕ) :
      f (successive (twisted r h b) l (u y)) = evalPowers r a l 0 y :=
    eval_successive r a b h u f move hc push l 0 y
  let L (l : List ℕ) := successive (twisted r h b) l (u y)
  let D (l : List ℕ) := evalPowers r a l 0 y
  rw [pair_expansion]
  change f (L [2,2,2] - 3 • L [3,2,1] + 3 • L [3,3] + 3 • L [4,1,1] -
    3 • L [4,2] - 3 • L [5,1] + 3 • L [6]) =
      D [2,2,2] - 3 • D [3,2,1] + 3 • D [3,3] + 3 • D [4,1,1] -
        3 • D [4,2] - 3 • D [5,1] + 3 • D [6]
  simp only [L,D,map_add,map_sub,map_nsmul,e]

include move hc push in
theorem four_action (ha : a 0 = 1) (aa : ∀ i j, Commute (a i) (a j))
    (hr : 0 < r) (y : G) :
    ∃ z : G, f (Todd.pairCubes (twisted r h b) (u y)) = (4 : ℤ) • z := by
  obtain ⟨d,hd⟩ := pair_divides a ha aa r hr
  refine ⟨d y,?_⟩
  rw [sum_action r a b h u f move hc push,hd]
  exact (natCast_zsmul (d y) 4).symm

end
end H4.Stacks433.EulerGeometry
