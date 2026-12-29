import LineSpace

/-!
# Polynomial sections on the union of two lines
-/

noncomputable section
namespace Kap15.Section
open Submodule Hilbert Hilbert.Graded Polynomial
open scoped Pointwise
variable {E ι κ : Type} [Field E]
local notation "M" => (ι → E[X])

def together (a b : κ → M) (l : E[X]) (n : ℕ) : Submodule E (M × M) :=
  lineSpace E (fun j => (a j,b j)) (n+1) ⊔
  lineSpace E (fun j => (l • a j,(-l) • b j)) n

def isolated (D : E[X]) : (ι → E) →ₗ[E] (M × M) where
  toFun c := (fun i => C (c i) * D,0)
  map_add' c d := by ext <;> simp [add_mul]
  map_smul' c d := by ext <;> simp [smul_eq_C_mul,mul_assoc]

def atNode (t : E) : Submodule E (M × M) where
  carrier := {x | ∀ i, (x.1 i).eval t = (x.2 i).eval t}
  zero_mem' := fun _ => rfl
  add_mem' := fun {x y} hx hy i => by simp [hx i,hy i]
  smul_mem' := fun c x hx i => by simp [smul_eq_C_mul,hx i]

variable {a b : κ → M} {l D : E[X]} {t : E} {n : ℕ}

theorem isolated_inj (hD : D ≠ 0) :
    Function.Injective (isolated (ι := ι) D) := by
  intro c d he
  exact funext fun i => C_injective
    (mul_right_cancel₀ hD (congrFun (congrArg Prod.fst he) i))

theorem together_prod (hl : l.natDegree = 1) (a b : κ → M) (n : ℕ) :
    together a b l n ≤ (lineSpace E a (n+1)).prod (lineSpace E b (n+1)) := by
  refine sup_le (lineSpace_le.mpr ?_) (lineSpace_le.mpr ?_)
  · intro j p hp
    exact ⟨section_mem a j hp,section_mem b j hp⟩
  · intro j p hp
    have hd : (p*l).natDegree ≤ n+1 := natDegree_mul_le.trans (by omega)
    have hd' : (p*(-l)).natDegree ≤ n+1 := natDegree_mul_le.trans (by rw [natDegree_neg];omega)
    constructor
    · change p • l • a j ∈ lineSpace E a (n+1)
      rw [←mul_smul]; exact section_mem a j hd
    · change p • (-l) • b j ∈ lineSpace E b (n+1)
      rw [←mul_smul]; exact section_mem b j hd'

set_option maxHeartbeats 550000 in
theorem together_node {a b : κ → ι → E[X]} {l : E[X]} {t : E} (ht : l.eval t = 0) (he : ∀ (j : κ) (i : ι), Polynomial.eval t (a j i) = Polynomial.eval t (b j i))
    (n : ℕ) : together a b l n ≤ atNode (ι := ι) t := by
  refine sup_le (lineSpace_le.mpr ?_) (lineSpace_le.mpr ?_)
  · intro j p _ i
    change (p * a j i).eval t = (p * b j i).eval t
    rw [eval_mul,eval_mul,he]
  · intro j p _ i
    change (p * (l*a j i)).eval t = (p * (-l*b j i)).eval t
    simp [ht]

set_option maxHeartbeats 550000 in
theorem isolated_inf {a b : κ → ι → E[X]} {l D : E[X]} {t : E} (hD : D.eval t ≠ 0) (ht : l.eval t = 0)
    (he : ∀ (j : κ) (i : ι), Polynomial.eval t (a j i) = Polynomial.eval t (b j i)) (n : ℕ) :
    together a b l n ⊓ LinearMap.range (isolated (ι := ι) D) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨hx,c,rfl⟩
  have he' : c = 0 := by
    funext i
    have hh := together_node ht he n hx i
    change (C (c i) * D).eval t = (0 : E[X]).eval t at hh
    rw [eval_mul,eval_C,eval_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right hD
  rw [he',map_zero]
  exact zero_mem _

theorem diagonal_mem (a b : κ → M) (l : E[X]) (j : κ) {p : E[X]} (hp : p.natDegree ≤ n+1) :
    (p • a j, p • b j) ∈ together a b l n :=
  Submodule.mem_sup_left (section_mem _ j hp)

theorem off_mem (a b : κ → M) (l : E[X]) (j : κ) {p : E[X]} (hp : p.natDegree ≤ n) :
    (p • l • a j, p • (-l) • b j) ∈ together a b l n :=
  Submodule.mem_sup_right (section_mem _ j hp)

theorem vanishing [NeZero (2 : E)] (a b : κ → M) (hl : l.natDegree = 1)
    (j : κ) {p : E[X]} (hp : p.natDegree ≤ n+1) (h : l ∣ p) :
    (p • a j, (0 : M)) ∈ together a b l n := by
  by_cases h0 : p = 0
  · rw [h0,zero_smul];exact zero_mem _
  obtain ⟨q,rfl⟩ := h
  have hl0 := left_ne_zero_of_mul h0
  have hq0 := right_ne_zero_of_mul h0
  have hq : q.natDegree ≤ n := by rw [natDegree_mul hl0 hq0,hl] at hp;omega
  have hd := add_mem (diagonal_mem a b l j hp) (off_mem a b l j hq)
  have h2 : (2:E) • ((l*q) • a j,(0:M)) =
      ((l*q) • a j,(l*q) • b j) + (q • l • a j,q • (-l) • b j) := by
    rw [two_smul E,neg_smul,smul_neg,←mul_smul,←mul_smul,mul_comm q l]
    simp
  have hx := (together a b l n).smul_mem (2:E)⁻¹ (h2.symm ▸ hd :
    (2:E) • ((l*q) • a j,(0:M)) ∈ together a b l n)
  rwa [inv_smul_smul₀ (NeZero.ne (2:E))] at hx

end Kap15.Section
#print axioms Kap15.Section.vanishing
#print axioms Kap15.Section.isolated_inf
