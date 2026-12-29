import Fair
import PolynomialStep
import IndexTower

/-! A local link to the independently checked field and index results. -/
namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
open KaplanskyUInvariant Kap15


-- Generic division in dimension 15.
def H1 : Prop :=
  let R₀ := MvPolynomial (Fin 15) ℚ
  let K₀ := FractionRing R₀
  let a₀ : Fin 15 → K₀ := fun i => algebraMap R₀ K₀ (MvPolynomial.X i)
  NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K₀ a₀))

-- Preservation of the lower bound 64 for the even Clifford index.
def H2 : Prop :=
  let Mat : ∀ (E : Type) [CommRing E], (Fin 15 → E) → Prop := fun E _ a =>
    ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra E D)
      (_ : Module.Finite E D) (_ : NoZeroDivisors D),
      Module.finrank E D = 4096 ∧
        Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares E a) ≃ₐ[E]
          Matrix (Fin 2) (Fin 2) D)
  ∀ (F : Type) [Field F] [NeZero (2 : F)] (a : Fin 15 → F),
    (∀ i, a i ≠ 0) →
    (NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a)) ∨ Mat F a) →
    ∀ b : Fin 16 → F, (∀ y : Fin 16 → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    let R := MvPolynomial (Fin 14) F
    let L := FractionRing R
    let δ : L := - (algebraMap F L (b (Fin.castSucc (Fin.last 14))))⁻¹ *
      (algebraMap F L (b (Fin.last 15)) +
        ∑ k : Fin 14, algebraMap F L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    let aQ : Fin 15 → Q := fun i => algebraMap F Q (a i)
    NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q aQ)) ∨ Mat Q aQ

-- A first loss simultaneous with a drop from index 128 to index 64.
-- This is the division case of the polynomial obstruction.
def H3 : Prop :=
  let Mat : ∀ (E : Type) [CommRing E], (Fin 15 → E) → Prop := fun E _ a =>
    ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra E D)
      (_ : Module.Finite E D) (_ : NoZeroDivisors D),
      Module.finrank E D = 4096 ∧
        Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares E a) ≃ₐ[E]
          Matrix (Fin 2) (Fin 2) D)
  ∀ (F : Type) [Field F] [CharZero F] (a : Fin 15 → F),
    (∀ x : Fin 15 → F, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a)) →
    ∀ b : Fin 16 → F, (∀ y : Fin 16 → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    let R := MvPolynomial (Fin 14) F
    let L := FractionRing R
    let δ : L := - (algebraMap F L (b (Fin.castSucc (Fin.last 14))))⁻¹ *
      (algebraMap F L (b (Fin.last 15)) +
        ∑ k : Fin 14, algebraMap F L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    Mat Q (fun i => algebraMap F Q (a i)) →
    let p : R := MvPolynomial.C (b (Fin.last 15)) +
      ∑ k : Fin 14, MvPolynomial.C (b k.castSucc.castSucc) * (MvPolynomial.X k : R) ^ 2
    ∀ U V : Fin 15 → R,
      MvPolynomial.C (b (Fin.castSucc (Fin.last 14))) *
        (∑ j, MvPolynomial.C (a j) * U j ^ 2) =
        p * (∑ j, MvPolynomial.C (a j) * V j ^ 2) →
      (∑ j, MvPolynomial.C (a j) * U j * V j) = 0 →
      U = 0 ∧ V = 0

-- A later loss, after the first index drop. Quantifying over all predicates
-- closed under the displayed extensions retains the whole finite history.
section
open MvPolynomial
def H4 : Prop :=
  let R₀ := MvPolynomial (Fin 15) ℚ
  let K₀ := FractionRing R₀
  let a₀ : Fin 15 → K₀ := fun i => algebraMap R₀ K₀ (X i)
  let Mat : ∀ (E : Type) [CommRing E], (Fin 15 → E) → Prop := fun E _ a =>
    ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra E D)
      (_ : Module.Finite E D) (_ : NoZeroDivisors D),
      Module.finrank E D = 4096 ∧
        Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares E a) ≃ₐ[E]
          Matrix (Fin 2) (Fin 2) D)
  let Reach : ∀ (E : Type) [Field E], (K₀ →+* E) → Prop := fun E _ p =>
    ∀ P : ∀ (L : Type) [Field L], (K₀ →+* L) → Prop,
    P K₀ (RingHom.id K₀) →
    (∀ (L : Type) [Field L] (r : K₀ →+* L), P L r →
      ∀ (b : Fin 16 → L), (∀ y : Fin 16 → L, (∑ i, b i * y i ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 14) L
      let T := FractionRing R
      let δ : T := - (algebraMap L T (b (Fin.castSucc (Fin.last 14))))⁻¹ *
        (algebraMap L T (b (Fin.last 15)) +
          ∑ k : Fin 14, algebraMap L T (b k.castSucc.castSucc) *
            (algebraMap R T (X k)) ^ 2)
      let Q := QuadraticAlgebra T δ 0
      ∀ [Fact (∀ x : T, x ^ 2 ≠ δ + 0 * x)], P Q ((algebraMap L Q).comp r)) →
    P E p
  ∀ (F : Type) [Field F] [CharZero F] (p : K₀ →+* F),
    let a : Fin 15 → F := fun i => p (a₀ i)
    Reach F p → (∀ x : Fin 15 → F, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    Mat F a →
    ∀ b : Fin 16 → F, (∀ y : Fin 16 → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    let R := MvPolynomial (Fin 14) F
    let p : R := C (b (Fin.last 15)) +
      ∑ k : Fin 14, C (b k.castSucc.castSucc) * (X k : R) ^ 2
    ∀ U V : Fin 15 → R,
      C (b (Fin.castSucc (Fin.last 14))) *
        (∑ j, C (a j) * U j ^ 2) =
        p * (∑ j, C (a j) * V j ^ 2) →
      (∑ j, C (a j) * U j * V j) = 0 →
      U = 0 ∧ V = 0
end

set_option maxHeartbeats 2800000 in
theorem main : H1 → H2 → H3 → H4 →
    type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen := by
  classical
  intro h1 h2 h3 h4
  let R₀ := MvPolynomial (Fin 15) ℚ
  let K₀ := FractionRing R₀
  let a₀ : Fin 15 → K₀ := fun i => algebraMap R₀ K₀ (MvPolynomial.X i)
  let Mat : ∀ (E : Type) [CommRing E], (Fin 15 → E) → Prop := fun E _ a =>
    ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra E D)
      (_ : Module.Finite E D) (_ : NoZeroDivisors D),
      Module.finrank E D = 4096 ∧
        Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares E a) ≃ₐ[E]
          Matrix (Fin 2) (Fin 2) D)
  let Reach : ∀ (E : Type) [Field E], (K₀ →+* E) → Prop := fun E _ p =>
    ∀ P : ∀ (L : Type) [Field L], (K₀ →+* L) → Prop,
    P K₀ (RingHom.id K₀) →
    (∀ (L : Type) [Field L] (r : K₀ →+* L), P L r →
      ∀ (b : Fin 16 → L), (∀ y : Fin 16 → L, (∑ i, b i * y i ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 14) L
      let T := FractionRing R
      let δ : T := - (algebraMap L T (b (Fin.castSucc (Fin.last 14))))⁻¹ *
        (algebraMap L T (b (Fin.last 15)) +
          ∑ k : Fin 14, algebraMap L T (b k.castSucc.castSucc) *
            (algebraMap R T (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra T δ 0
      ∀ [Fact (∀ x : T, x ^ 2 ≠ δ + 0 * x)], P Q ((algebraMap L Q).comp r)) →
    P E p
  let Good : ∀ (F : Type) [Field F], (K₀ →+* F) → Prop := fun F _ p =>
    let a : Fin 15 → F := fun i => p (a₀ i)
    Reach F p ∧ (NoZeroDivisors (CliffordAlgebra.even
        (QuadraticMap.weightedSumSquares F a)) ∨ Mat F a) ∧
      (∀ x : Fin 15 → F, (∑ j, a j * x j ^ 2) = 0 → x = 0)
  have : Countable R₀ := countable_mvPolynomial_fin 15 ℚ
  have : Countable K₀ := countable_fractionRing R₀
  have hn : ∀ i, a₀ i ≠ 0 := by
    intro i h
    exact MvPolynomial.X_ne_zero i (IsFractionRing.injective R₀ K₀ (h.trans (map_zero _).symm))
  apply stable_value K₀ a₀ Good
  · exact ⟨fun _ base _ => base, Or.inl h1, anisotropic_of_even_domain a₀ hn h1⟩
  · exact fun _ _ _ h => h.2.2
  intro F _ _ p h b
  have : CharZero F :=
    ⟨fun i j hij => Nat.cast_injective (R := K₀)
      (p.injective ((map_natCast p i).trans (hij.trans (map_natCast p j).symm)))⟩
  let a : Fin 15 → F := fun i => p (a₀ i)
  have ha : ∀ i, a i ≠ 0 := fun i => (map_ne_zero p).mpr (hn i)
  obtain ⟨hr, hi, hx⟩ := h
  by_cases hb : ∀ y : Fin 16 → F, (∑ j, b j * y j ^ 2) = 0 → y = 0
  · have hb' := anisotropic_coeff_ne_zero b hb
    let R := MvPolynomial (Fin 14) F
    let L := FractionRing R
    let δ : L := - (algebraMap F L (b (Fin.castSucc (Fin.last 14))))⁻¹ *
      (algebraMap F L (b (Fin.last 15)) +
        ∑ k : Fin 14, algebraMap F L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    have : Fact (∀ x : L, x ^ 2 ≠ δ + 0 * x) :=
      ⟨quadric_radicand_not_sq_gen 13 b hb'⟩
    have : Countable R := countable_mvPolynomial_fin 14 F
    have : Countable L := countable_fractionRing R
    let g : F →+* Q := algebraMap F Q
    have hr' : Reach Q (g.comp p) := by
      intro P hP keep
      exact keep F p (hr P hP keep) b hb
    have hi' : NoZeroDivisors (CliffordAlgebra.even
        (QuadraticMap.weightedSumSquares Q (fun i => g (a i)))) ∨ Mat Q (fun i => g (a i)) :=
      h2 F a ha hi b hb
    refine ⟨Q, inferInstance, countable_quadraticAlgebra L δ 0, g, ⟨hr', hi', ?_⟩,
      quadric_isotropic_point_gen 13 b hb'⟩
    rcases hi' with hd' | hm'
    · exact anisotropic_of_even_domain (fun i => g (a i))
        (fun i => (map_ne_zero g).mpr (ha i)) hd'
    apply quadric_anisotropic_of_poly_obstruction (d := 7) a b hb
    rcases hi with hd | hm
    · exact h3 F a hx hd b hb hm'
    · exact h4 F p hr hx hm b hb
  · push Not at hb
    obtain ⟨y, hy, hne⟩ := hb
    exact ⟨F, inferInstance, inferInstance, RingHom.id F,
      by rw [RingHom.id_comp]; exact ⟨hr, hi, hx⟩, y, hne, hy⟩

theorem seed_verified : H1 := Seed.generic_even_division 15
theorem index_verified : H2 := Index.preserve_index 7 (by decide)
theorem of_two_obstructions (h3 : H3) (h4 : H4) :
    type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen := main seed_verified index_verified h3 h4
#print axioms of_two_obstructions
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
