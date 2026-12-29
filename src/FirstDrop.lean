import ExactDrop
import Converse

/-!
# A first drop on the actual finite history

Passed F f remembers the existence of a first drop with a full frame,
followed by any number of the allowed extensions. No arbitrary matrix
case is used in the preservation criterion.
-/

namespace Kap15.Drop
open KaplanskyUInvariant Index
open scoped TensorProduct

theorem monotone {K E : Type} [Field K] [Field E] [NeZero (2 : K)] [Algebra K E]
    (a : Fin 15 → K)
    (h : NoZeroDivisors (EvenAlg (fun i => algebraMap K E (a i)))) :
    NoZeroDivisors (EvenAlg a) := by
  let e := cliffordEvenBaseChange (E := E) a
  have : NoZeroDivisors (E ⊗[K] EvenAlg a) :=
    Function.Injective.noZeroDivisors e.symm e.symm.injective (map_zero _) (map_mul _)
  let j : EvenAlg a →ₐ[K] E ⊗[K] EvenAlg a := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K E).injective
  exact Function.Injective.noZeroDivisors j hj (map_zero _) (map_mul _)

inductive Passed : ∀ (F : Type) [Field F], (K₀ →+* F) → Prop
  | enter {F : Type} [Field F] {f : K₀ →+* F}
      (prior : Reached F f) (hd : NoZeroDivisors (EvenAlg (coeff f)))
      (b : Fin 16 → F) (hb : Aniso b)
      [hn : Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0 * r)]
      (hf : Frame (A := EvenAlg (coeff f)) (weights b)) :
      Passed (Quad b) ((algebraMap F (Quad b)).comp f)
  | extend {F : Type} [Field F] {f : K₀ →+* F}
      (prior : Passed F f) (b : Fin 16 → F) (hb : Aniso b)
      [hn : Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0 * r)] :
      Passed (Quad b) ((algebraMap F (Quad b)).comp f)

variable {F : Type} [Field F] {f : K₀ →+* F}

theorem Passed.reached (h : Passed F f) : Reached F f := by
  induction h with
  | enter prior _ b hb _ => exact Reached.extend prior b hb
  | extend _ b hb ih => exact Reached.extend ih b hb

theorem Passed.not_division (h : Passed F f) : ¬ NoZeroDivisors (EvenAlg (coeff f)) := by
  induction h with
  | @enter K inst g prior hd b hb hn hf =>
    have := charZero_stage g
    exact drop_of_frame (coeff_ne g) hd hf
  | @extend K inst g prior b hb hn ih =>
    have := charZero_stage g
    exact fun hh => ih (monotone (E := Quad b) (coeff g) hh)

theorem Passed.matrix (h : Passed F f) : MatrixCase (coeff f) :=
  (index_tower h.reached).resolve_left h.not_division

theorem passed_of_not_division (h : Reached F f) (hn : ¬ NoZeroDivisors (EvenAlg (coeff f))) :
    Passed F f := by
  induction h with
  | base => exact (hn (Seed.generic_even_division 15)).elim
  | @extend K inst g prior b hb hd ih =>
    have := charZero_stage g
    by_cases d : NoZeroDivisors (EvenAlg (coeff g))
    · exact Passed.enter prior d b hb (frame_of_drop (coeff_ne g) d hn)
    · exact Passed.extend (ih d) b hb

theorem passed_iff (h : Reached F f) :
    Passed F f ↔ ¬ NoZeroDivisors (EvenAlg (coeff f)) :=
  ⟨Passed.not_division, passed_of_not_division h⟩

theorem passed_of_isotropic (h : Reached F f) (bad : ¬ Aniso (coeff f)) : Passed F f :=
  passed_of_not_division h fun hd => bad (aniso_at_division f hd)

theorem passed_has_square_step (h : Passed F f) :
    ∃ (K : Type) (_ : Field K) (g : K₀ →+* K) (b : Fin 16 → K),
      Reached K g ∧ NoZeroDivisors (EvenAlg (coeff g)) ∧ Aniso b ∧
      Frame (A := EvenAlg (coeff g)) (weights b) ∧ IsSquare (∏ i, b i) ∧
      ∃ j : Quad b →+* F, j.comp ((algebraMap K (Quad b)).comp g) = f := by
  induction h with
  | @enter K inst g prior hd b hb hn hf =>
    have := charZero_stage g
    exact ⟨K, inst, g, b, prior, hd, hb, hf,
      square_of_frame (coeff_ne g) (anisotropic_coeff_ne_zero b hb) hf, RingHom.id _, rfl⟩
  | @extend K inst g prior b hb hn ih =>
    obtain ⟨L, il, k, c, h, hd, hc, hf, hs, j, hj⟩ := ih
    refine ⟨L, il, k, c, h, hd, hc, hf, hs, (algebraMap K (Quad b)).comp j, ?_⟩
    rw [RingHom.comp_assoc, hj]

theorem first_loss_cases (hl : FirstLoss) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (g : K₀ →+* K) (b : Fin 16 → K),
      Reached K g ∧ Aniso (coeff g) ∧ Aniso b ∧ Pencil (coeff g) b ∧
      ((NoZeroDivisors (EvenAlg (coeff g)) ∧
        Frame (A := EvenAlg (coeff g)) (weights b) ∧ IsSquare (∏ i, b i)) ∨
       (Passed K g ∧ MatrixCase (coeff g))) := by
  obtain ⟨K, inst, cz, g, b, hr, _, ha, hb, _, hp⟩ := hl
  have := notSquare hb
  refine ⟨K, inst, cz, g, b, hr, ha, hb, hp, ?_⟩
  by_cases hd : NoZeroDivisors (EvenAlg (coeff g))
  · have h := passed_of_isotropic (Reached.extend hr b hb) (hp.not_aniso hb)
    have hf := frame_of_drop (b := b) (coeff_ne g) hd h.not_division
    exact Or.inl ⟨hd, hf, square_of_frame (coeff_ne g) (anisotropic_coeff_ne_zero b hb) hf⟩
  · have h := passed_of_not_division hr hd
    exact Or.inr ⟨h, h.matrix⟩

theorem of_passed (h : ∀ {K : Type} [Field K] {g : K₀ →+* K}, Passed K g → Aniso (coeff g)) :
    IsUInvariant 15 := by
  apply of_reached
  intro K i g hr
  by_contra bad
  exact bad (h (passed_of_isotropic hr bad))

end Kap15.Drop
