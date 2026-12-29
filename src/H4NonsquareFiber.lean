import H4AnisoEight

/-! In the next generic fiber the determinant of the homogenization is nonsquare.
The polynomial calculation is already used in Kap15.Tower for the quadric chart. -/
noncomputable section
open AlgebraicGeometry Polynomial
namespace Kap15.H4Coordinates.Cuts.Pencil

variable {F : Type} [Field F] [CharZero F]
set_option maxHeartbeats 480000

theorem nonsquare_scaled (u v d : F) (hu : u ≠ 0) (hv : v ≠ 0) (hd : d ≠ 0) :
    let ι := algebraMap F[X] (FractionRing F[X])
    ¬ IsSquare (ι (C u + C v * X ^ 2) * ι (C d)) := by
  let L := FractionRing F[X]
  let ι := algebraMap F[X] L
  have e : ι (C u + C v * X ^ 2) * ι (C d) = ι (C (d*u) + C (d*v) * X ^ 2) := by
    rw [← map_mul,map_mul C,map_mul C,mul_assoc (C d),← mul_add,mul_comm (C d)]
  change ¬ IsSquare (ι (C u + C v * X ^ 2) * ι (C d))
  rw [e]
  rintro ⟨r,hr⟩
  obtain ⟨⟨p,q⟩,hp⟩ := IsLocalization.surj (nonZeroDivisors F[X]) r
  apply poly_not_sq_of_quad (mul_ne_zero hd hu) (mul_ne_zero hd hv)
    (p := p) (nonZeroDivisors.ne_zero q.property)
  apply IsFractionRing.injective F[X] L
  change r * ι q.val = ι p at hp
  change ι _ = ι _
  rw [map_pow,map_mul,map_pow,← hp,mul_pow,hr,sq r]

theorem fiber_det {n : ℕ} (c : F) (hc : c ≠ 0) (b : Fin (n+6) → F)
    (hb : ∀ i, b i ≠ 0) :
    let ι := algebraMap F[X] (FractionRing F[X])
    ¬ IsSquare (ι (C c + C (b 0) * X ^ 2) * ∏ i, (ι ∘ C ∘ tail b) i) := by
  dsimp only [Function.comp_apply]
  rw [← map_prod,← map_prod]
  exact nonsquare_scaled c (b 0) _ hc (hb 0) (Finset.prod_ne_zero_iff.mpr (fun i _ => hb i.succ))

/-- The quadratic part has rank seven. The full rank-eight form has nonsquare
determinant, ruling out similarity to a threefold Pfister form. -/
def SevenNonsquareAt (r : ℤ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (c : K) (b : Fin 7 → K),
    Aniso b → ¬ IsSquare (c * ∏ i, b i) → AffineTwoZeroAt r (Spec (.of (Model c b)))

abbrev SevenNonsquare := SevenNonsquareAt 0

theorem nine_of_seven_at {r : ℤ} (h : SevenNonsquareAt r) : NineAt r := by
  intro K _ _ c hc b hb
  apply reduce_one (n := 2) c b hb
  let E := FractionRing K[X]
  let ι := algebraMap K[X] E
  let d := ι ∘ C ∘ tail b
  by_cases e : Aniso d
  · exact h _ d e (fiber_det c hc b hb)
  · apply AffineTwoZero.at_coeff _ r
    apply isotropic_zero (n := 0) _ d _ e
    intro i
    exact (map_ne_zero_iff ι (IsFractionRing.injective K[X] E)).mpr (C_ne_zero.mpr (hb i.succ))

theorem nine_of_seven (h : SevenNonsquare) : Nine := nine_of_seven_at h

theorem squareGeneration_of_seven (h : SevenNonsquare) : SquareGeneration :=
  squareGeneration_iff_affine.mpr (affineVanishing_iff_nine.mpr (nine_of_seven h))

#print axioms fiber_det
#print axioms squareGeneration_of_seven
end Kap15.H4Coordinates.Cuts.Pencil
end
