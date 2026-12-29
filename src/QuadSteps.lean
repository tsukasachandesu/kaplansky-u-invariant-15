import Schedule
import Base

/-!
# The particular field tower for the fifteen-dimensional problem

A stage remembers the original coefficient field inside the current field.
Only nonsingular, anisotropic sixteen-forms require a new field. A single
induction principle on finite extensions suffices, without conditions on
infinite unions of cycles.
-/

namespace Kap15
open KaplanskyUInvariant QuadraticMap

abbrev R₀ := MvPolynomial (Fin 15) ℚ
abbrev K₀ := FractionRing R₀

noncomputable def coeff₀ (j : Fin 15) : K₀ := algebraMap R₀ K₀ (MvPolynomial.X j)

theorem coeff₀_ne (j : Fin 15) : coeff₀ j ≠ 0 := by
  intro h
  exact MvPolynomial.X_ne_zero j (IsFractionRing.injective R₀ K₀ (h.trans (map_zero _).symm))

abbrev Poly14 (F : Type) [Field F] := MvPolynomial (Fin 14) F
abbrev Rat14 (F : Type) [Field F] := FractionRing (Poly14 F)

noncomputable def rad {F : Type} [Field F] (b : Fin 16 → F) : Rat14 F :=
  - (algebraMap F (Rat14 F) (b (Fin.castSucc (Fin.last 14))))⁻¹ *
    (algebraMap F (Rat14 F) (b (Fin.last 15)) +
      ∑ k : Fin 14, algebraMap F (Rat14 F) (b k.castSucc.castSucc) *
        (algebraMap (Poly14 F) (Rat14 F) (MvPolynomial.X k)) ^ 2)

abbrev Quad {F : Type} [Field F] (b : Fin 16 → F) := QuadraticAlgebra (Rat14 F) (rad b) 0

def Aniso {n : ℕ} {F : Type} [CommRing F] (a : Fin n → F) : Prop :=
  ∀ x : Fin n → F, (∑ i, a i * x i ^ 2) = 0 → x = 0

theorem notSquare {F : Type} [Field F] [NeZero (2 : F)] {b : Fin 16 → F}
    (hb : Aniso b) : Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0 * r) :=
  ⟨quadric_radicand_not_sq_gen 13 b (anisotropic_coeff_ne_zero b hb)⟩

theorem quad_countable {F : Type} [Field F] [Countable F] (b : Fin 16 → F) :
    Countable (Quad b) := by
  have : Countable (Poly14 F) := countable_mvPolynomial_fin 14 F
  have : Countable (Rat14 F) := countable_fractionRing (Poly14 F)
  exact countable_quadraticAlgebra (Rat14 F) (rad b) 0

theorem quad_splits {F : Type} [Field F] [NeZero (2 : F)] {b : Fin 16 → F}
    (hb : Aniso b) :
    ∃ y : Fin 16 → Quad b, y ≠ 0 ∧ ∑ j, algebraMap F (Quad b) (b j) * y j ^ 2 = 0 :=
  quadric_isotropic_point_gen 13 b (anisotropic_coeff_ne_zero b hb)

theorem split_step (F : Type) [Field F] [Countable F] [NeZero (2 : F)] (b : Fin 16 → F) :
    ∃ (E : Type) (_ : Field E) (_ : Countable E) (j : F →+* E) (x : Fin 16 → E),
      x ≠ 0 ∧ ∑ i, j (b i) * x i ^ 2 = 0 := by
  by_cases hb : Aniso b
  · have := notSquare hb
    exact ⟨Quad b, inferInstance, quad_countable b, algebraMap F (Quad b), quad_splits hb⟩
  · unfold Aniso at hb
    push Not at hb
    obtain ⟨x, hz, hx⟩ := hb
    exact ⟨F, inferInstance, inferInstance, RingHom.id F, x, hx, hz⟩

noncomputable def coeff {F : Type} [Field F] (f : K₀ →+* F) (j : Fin 15) := f (coeff₀ j)

theorem coeff_ne {F : Type} [Field F] (f : K₀ →+* F) (j : Fin 15) : coeff f j ≠ 0 :=
  fun h => coeff₀_ne j (f.injective (h.trans (map_zero _).symm))

theorem charZero_stage {F : Type} [Field F] (f : K₀ →+* F) : CharZero F := by
  refine ⟨fun a b h => ?_⟩
  exact Nat.cast_injective (R := K₀) (f.injective (by simpa only [map_natCast] using h))

/-- Only actual finite sequences of extensions starting at the generic form are admitted.
An arbitrary field carrying a 15-form of large Clifford index need not work. -/
inductive Reached : ∀ (F : Type) [Field F], (K₀ →+* F) → Prop
  | base : Reached K₀ (RingHom.id K₀)
  | extend {F : Type} [Field F] {f : K₀ →+* F}
      (prior : Reached F f) (b : Fin 16 → F) (hb : Aniso b)
      [hn : Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0 * r)] :
      Reached (Quad b) ((algebraMap F (Quad b)).comp f)

theorem advance (F : Type) [Field F] [Countable F] (f : K₀ →+* F)
    (h : Reached F f) (b : Fin 16 → F) :
    ∃ (E : Type) (_ : Field E) (_ : Countable E) (g : F →+* E),
      Reached E (g.comp f) ∧ ∃ y : Fin 16 → E, y ≠ 0 ∧ ∑ i, g (b i) * y i ^ 2 = 0 := by
  have := charZero_stage f
  by_cases hb : Aniso b
  · have := notSquare hb
    exact ⟨Quad b, inferInstance, quad_countable b, algebraMap F (Quad b),
      Reached.extend h b hb, quad_splits hb⟩
  · unfold Aniso at hb
    push Not at hb
    obtain ⟨x, hz, hx⟩ := hb
    exact ⟨F, inferInstance, inferInstance, RingHom.id F, by rw [RingHom.id_comp]; exact h, x, hx, hz⟩

/-- Fairness ensures that any sixteen coefficients in the colimit are treated
by a single finite transition. Nontrivial zeros also descend to a finite stage. -/
theorem of_reached (lower : ∀ (F : Type) [Field F] (f : K₀ →+* F),
    Reached F f → Aniso (coeff f)) : IsUInvariant 15 := by
  have : Countable R₀ := countable_mvPolynomial_fin 15 ℚ
  have : Countable K₀ := countable_fractionRing R₀
  obtain ⟨G, fieldG, trans, directed, base, kept, compat, split⟩ :=
    Schedule.scheduled_tower (n := 15) (Good := Reached) Reached.base
      (Schedule.successor_exists advance)
  have : NeZero (2 : G 0) := NeZero.nat_of_injective (n := 2) (base 0).injective
  apply isUInvariant_of_tower 15 G trans (coeff (base 0)) _ split
  intro j x hx
  apply lower (G j) (base j) (kept j) x
  have map_base (i : Fin 15) :
      trans 0 j (Nat.zero_le j) (coeff (base 0) i) = coeff (base j) i :=
    DFunLike.congr_fun (compat 0 j (Nat.zero_le j)) (coeff₀ i)
  simpa only [map_base] using hx

end Kap15
