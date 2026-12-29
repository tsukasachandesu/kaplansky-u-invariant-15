import SharedDrop

/-!
# An integral spanning family for anticommuting generators

Boolean masks index the same words before and after specialization.
The stability argument works over the polynomial base ring itself.
-/
noncomputable section
namespace Kap15.Words
open Submodule
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}

def word : {k : ℕ} → (Fin k → A) → (Fin k → Bool) → A
  | 0, _, _ => 1
  | k+1, g, p => (if p 0 then g 0 else 1) *
    word (fun i : Fin k => g i.succ) (fun i => p i.succ)

theorem cons_word {g : Fin (n+1) → A} (b : Bool) (p : Fin n → Bool) :
    word g (Fin.cons b p) = (if b then g 0 else 1) * word (fun i => g i.succ) p := by
  simp only [word,Fin.cons_zero,Fin.cons_succ]

theorem word_zero (g : Fin n → A) : word g (fun _ => false) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,ih]; simp

theorem map_word {B : Type} [Ring B] (f : A →+* B) (g : Fin n → A) (p : Fin n → Bool) :
    f (word g p) = word (fun i => f (g i)) p := by
  induction n with
  | zero => exact map_one f
  | succ n ih =>
    rw [word,map_mul,ih,word]
    split <;> simp only [map_one]

theorem letter_mul {g : Fin n → A} {w : Fin n → R}
    (hs : ∀ i, g i*g i = algebraMap R A (w i))
    (ha : ∀ i j, i ≠ j → g i*g j = -(g j*g i)) (i : Fin n) (p : Fin n → Bool) :
    ∃ (r : R) (q : Fin n → Bool), g i * word g p = r • word g q := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let t (j : Fin n) := g j.succ
    let u (j : Fin n) := p j.succ
    rw [word]
    change ∃ r q, g i * ((if p 0 then g 0 else 1) * word t u) = r • word g q
    cases i using Fin.cases with
    | zero =>
      cases e : p 0
      · refine ⟨1,Fin.cons true u,?_⟩
        simp only [cons_word,Bool.false_eq_true,↓reduceIte,one_mul,one_smul]
        <;> rfl
      · refine ⟨w 0, Fin.cons false u,?_⟩
        simp only [cons_word,Bool.false_eq_true,↓reduceIte,one_mul,←mul_assoc,hs,Algebra.smul_def]
        <;> rfl
    | succ i =>
      obtain ⟨r,q,h⟩ := ih (g := t) (w := fun j => w j.succ)
        (fun j => hs _) (fun j k l => ha _ _ (fun e => l (Fin.succ_injective _ e))) i u
      change g i.succ * word t u = r • word t q at h
      cases e : p 0
      · exact ⟨r,Fin.cons false q,by simp only [cons_word,Bool.false_eq_true,↓reduceIte,one_mul];exact h⟩
      · refine ⟨-r,Fin.cons true q,?_⟩
        rw [cons_word,if_pos rfl,←mul_assoc,ha _ _ (Fin.succ_ne_zero i),
          neg_mul,mul_assoc,h,Algebra.mul_smul_comm,neg_smul]
        <;> rfl

def space (R : Type) [CommRing R] [Algebra R A] (g : Fin n → A) : Submodule R A :=
  span R (Set.range (word g))

theorem space_one (R : Type) [CommRing R] [Algebra R A] (g : Fin n → A) :
    (1:A) ∈ space R g :=
  subset_span ⟨_,word_zero g⟩

theorem space_stable {g : Fin n → A} {w : Fin n → R}
    (hs : ∀ i, g i*g i = algebraMap R A (w i))
    (ha : ∀ i j, i ≠ j → g i*g j = -(g j*g i)) (i : Fin n) {x : A}
    (hx : x ∈ space R g) : g i * x ∈ space R g := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    obtain ⟨r,q,he⟩ := letter_mul hs ha i p
    rw [he]
    exact smul_mem _ _ (subset_span (Set.mem_range_self q))
  | zero => rw [mul_zero];exact zero_mem _
  | add x y _ _ ih ik => rw [mul_add];exact add_mem ih ik
  | smul c x _ ih => rw [Algebra.mul_smul_comm];exact smul_mem _ _ ih

theorem word_mul_mem {g : Fin n → A} {w : Fin n → R}
    (hs : ∀ i, g i*g i = algebraMap R A (w i))
    (ha : ∀ i j, i ≠ j → g i*g j = -(g j*g i)) {k : ℕ} (f : Fin k → Fin n)
    (p : Fin k → Bool) {x : A} (hx : x ∈ space R g) :
    word (g ∘ f) p * x ∈ space R g := by
  induction k with
  | zero => rwa [word,one_mul]
  | succ k ih =>
    rw [word,mul_assoc]
    have h := ih (fun i => f i.succ) (fun i => p i.succ)
    split
    · exact space_stable hs ha _ h
    · rw [one_mul]; exact h

theorem mul_mem {g : Fin n → A} {w : Fin n → R}
    (hs : ∀ i, g i*g i = algebraMap R A (w i))
    (ha : ∀ i j, i ≠ j → g i*g j = -(g j*g i)) {x y : A}
    (hx : x ∈ space R g) (hy : y ∈ space R g) : x*y ∈ space R g := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    exact word_mul_mem hs ha id p hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ ih ik => rw [add_mul]; exact add_mem ih ik
  | smul c x _ ih => rw [smul_mul_assoc]; exact smul_mem _ _ ih

def subalg {g : Fin n → A} {w : Fin n → R}
    (hs : ∀ i, g i*g i = algebraMap R A (w i))
    (ha : ∀ i j, i ≠ j → g i*g j = -(g j*g i)) : Subalgebra R A where
  carrier := space R g
  mul_mem' := mul_mem hs ha
  one_mem' := space_one R g
  zero_mem' := zero_mem (space R g)
  add_mem' := fun hx hy => add_mem hx hy
  algebraMap_mem' r := by
    change algebraMap R A r ∈ space R g
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ _ (space_one R g)

end Kap15.Words

