import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-! # Maintaining the field-valued data through a squaring step

The parameter may be squared but the field and its action never change.
No finiteness assumption on the index set is needed to find a mixed parity row.
-/
namespace H4.LM.Corrected.Pencil.Diagonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
variable {k L ι : Type} [Field k] [Field L] [Algebra k L]
    (ρ : L →ₐ[k] L) (p : ι → L) {i j : ι}

def Scaled (u : k) (w : ι → ℤ) : Prop := ∀ l, ρ (p l) = u ^ w l • p l

def Mixed (w : ι → ℤ) : Prop :=
  ∃ r s, p r ≠ 0 ∧ p s ≠ 0 ∧ w r % 2 = 0 ∧ w s % 2 = 1

variable {ρ p} {u : k} {w : ι → ℤ}

theorem Scaled.divide (h : Scaled ρ p u w) (hu : u ≠ 0) (i : ι) :
    Scaled ρ (fun l => p l / p i) u (fun l => w l - w i) := by
  intro l
  rw [map_div₀, h, h, zpow_sub₀ hu]
  simp only [Algebra.smul_def, map_div₀, mul_div_mul_comm]

theorem Scaled.mixed (h : Scaled ρ p u w) (hu : u ≠ 0) (hinj : Function.Injective fun a : ℤ => u ^ a)
    (hi : p i ≠ 0) (hj : p j ≠ 0) (hz : w i = 0) (hne : w j ≠ 0) :
    ∃ (v : k) (m : ι → ℤ), v ≠ 0 ∧ (Function.Injective fun a : ℤ => v ^ a) ∧
      Scaled ρ p v m ∧ Mixed p m := by
  classical
  generalize hn : (w j).natAbs = n
  induction n using Nat.strong_induction_on generalizing u w with
  | h n ih =>
    by_cases e : ∃ l, p l ≠ 0 ∧ w l % 2 = 1
    · obtain ⟨l,hl,he⟩ := e
      exact ⟨u,w,hu,hinj,h,i,l,hi,hl,by rw [hz]; decide,he⟩
    have half (l : ι) (hl : p l ≠ 0) : 2 * (w l / 2) = w l := by
      have : w l % 2 ≠ 1 := fun h₁ => e ⟨l,hl,h₁⟩
      omega
    have he := half j hj
    have hs : Scaled ρ p (u ^ (2 : ℤ)) (fun l => w l / 2) := by
      intro l
      change ρ (p l) = (u ^ (2 : ℤ)) ^ (w l / 2) • p l
      rw [h, ← zpow_mul]
      by_cases hl : p l = 0
      · simp [hl]
      · rw [half l hl]
    have hi' : Function.Injective fun a : ℤ => (u ^ (2 : ℤ)) ^ a := by
      intro a b hab
      simp only [← zpow_mul] at hab
      have hh : 2 * a = 2 * b := hinj hab
      omega
    exact ih (w j / 2).natAbs (by omega) hs (zpow_ne_zero _ hu) hi' (by simp [hz]) (by omega) rfl

theorem Scaled.normalize (h : Scaled ρ p u w) (hu : u ≠ 0)
    (hinj : Function.Injective fun a : ℤ => u ^ a)
    (hi : p i ≠ 0) (hj : p j ≠ 0) (hne : w i ≠ w j) :
    let q := fun l => p l / p i
    ∃ (v : k) (m : ι → ℤ), v ≠ 0 ∧ (Function.Injective fun a : ℤ => v ^ a) ∧
      Scaled ρ q v m ∧ Mixed q m := by
  intro q
  exact (h.divide hu i).mixed hu hinj (i := i) (j := j) (div_ne_zero hi hi)
    (div_ne_zero hj hi) (sub_self _) (sub_ne_zero.mpr hne.symm)

variable (p w)
abbrev Pair (w : ι → ℤ) := {i // w i % 2 = 0} × {j // w j % 2 = 1}

/-- Segre row of the products of opposite parity and the squares of all coordinates. -/
def nextRow (r : Pair w × ι) : L := p r.1.1 * p r.1.2 * p r.2 ^ 2
def nextWeight (r : Pair w × ι) : ℤ := w r.1.1 + w r.1.2 + 2 * w r.2

variable {p w}
theorem Scaled.next (h : Scaled ρ p u w) (hu : u ≠ 0) : Scaled ρ (nextRow p w) u (nextWeight w) := by
  intro l
  unfold nextRow nextWeight
  rw [map_mul, map_mul, map_pow, h, h, h, smul_pow, zpow_add₀ hu, zpow_add₀ hu,
    mul_comm (2 : ℤ), zpow_mul, zpow_ofNat, mul_smul_mul_comm, mul_smul_mul_comm]

theorem Mixed.next (h : Mixed p w) :
    ∃ r s, nextRow p w r ≠ 0 ∧ nextRow p w s ≠ 0 ∧ nextWeight w r ≠ nextWeight w s := by
  obtain ⟨i,j,hi,hj,ei,ej⟩ := h
  let q : Pair w := (⟨i,ei⟩,⟨j,ej⟩)
  refine ⟨(q,i),(q,j),mul_ne_zero (mul_ne_zero hi hj) (pow_ne_zero _ hi),
    mul_ne_zero (mul_ne_zero hi hj) (pow_ne_zero _ hj),?_⟩
  dsimp [nextWeight,q]
  omega

#print axioms Scaled.normalize
#print axioms Scaled.next
#print axioms Mixed.next
end H4.LM.Corrected.Pencil.Diagonal
