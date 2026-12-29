import H4RationalSquare
import H4LowPath

/-! The remaining obstruction can be restricted to anisotropic *homogeneous*
forms. The rank counts the coordinate set before dehomogenization. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Kap15.H4Coordinates.Cuts.Pencil
open QuadricCycle.Chart H4.Generic.Cycles H4.Generic.Cycles.Product
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem model_of_isotropic {F : Type} [Field F] [CharZero F] {n : ℕ} (c : F) (hc : c ≠ 0)
    (b : Fin (n+7) → F) (hb : ∀ i, b i ≠ 0) (hi : ¬ Aniso (Stereo.coeff c b)) :
    AffineTwoZero (Spec (.of (Model c b))) := by
  let a := Stereo.coeff c b
  have ha : ∀ i, a i ≠ 0 := by
    intro i
    cases i using Fin.cases with
    | zero => exact hc
    | succ i => simpa [a,Stereo.coeff] using hb i
  have h := affineTwo_of_equiv (chartEquiv a).symm.toRingEquiv (affine_of_isotropic a ha hi)
  rw [show tail a = b by ext i; simp [a,Stereo.coeff,tail],show a 0 = c from Fin.cons_zero ..] at h
  exact h

def AnisoNine : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (b : Fin 8 → F), Aniso (Stereo.coeff 1 b) →
    AffineTwoZero (Spec (.of (Model 1 b)))

theorem sectionGeneration_iff_anisoNine : SectionGeneration ↔ AnisoNine := by
  rw [sectionGeneration_iff_nine]
  constructor
  · intro h F _ _ b ha
    exact h 1 one_ne_zero b fun i => by
      simpa [Stereo.coeff] using anisotropic_coeff_ne_zero _ ha i.succ
  · intro h
    apply nine_iff_anisoEight.mpr
    intro F _ _ b hb
    by_cases hi : Aniso (Stereo.coeff 1 b)
    · exact h b hi
    · exact model_of_isotropic 1 one_ne_zero b (anisotropic_coeff_ne_zero b hb) hi

/-- A sufficient condition in one fewer variable. -/
def AnisoNonsquare : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (c : F) (b : Fin 7 → F),
    Aniso (Stereo.coeff c b) → ¬ IsSquare (c * ∏ i, b i) → AffineTwoZero (Spec (.of (Model c b)))

theorem seven_of_anisoNonsquare (h : AnisoNonsquare) : SevenNonsquare := by
  intro F _ _ c b hb hd
  by_cases ha : Aniso (Stereo.coeff c b)
  · exact h c b ha hd
  have hc : c ≠ 0 := by rintro rfl; exact hd (by simp)
  exact model_of_isotropic c hc b (anisotropic_coeff_ne_zero b hb) ha

theorem sections_of_anisoNonsquare (h : AnisoNonsquare) : SectionGeneration :=
  sectionGeneration_of_squares (squareGeneration_of_seven (seven_of_anisoNonsquare h))

theorem quadricInput_of_anisoNine (h : AnisoNine) : LowFlag.QuadricInput :=
  LowFlag.quadricInput_of_sections (sectionGeneration_iff_anisoNine.mpr h)

/-- The two equalities of subgroups in H4's Chow group. Coefficient 0
means integral cycles, and coefficient 8 gives the reduction used in H4. -/
def ChowGeneration (m : ℤ) : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] {n : ℕ}, 9 ≤ n+5 →
    ∀ (a : Fin (n+5) → F) (ha : ∀ i, a i ≠ 0) (g : Spec (.of E) ⟶ Spec (.of F)),
    degree (pullback g (projectBase a)) m 1 =
      AddSubgroup.zmultiples (prime m (hyperplane a g ha)) ∧
    degree (pullback g (projectBase a)) m 2 =
      AddSubgroup.zmultiples (prime m (doubleCut a g ha))

theorem chow_of_anisoNine (h : AnisoNine) (m : ℤ) : ChowGeneration m := by
  intro F E _ _ _ n hn a ha g
  have h2 := (sectionGeneration_iff_anisoNine.mpr h hn a ha g).2
  exact ⟨chow_one a g ha m,h2.degree_eq (by simpa using doubleCut_codim a ha g) m⟩

theorem chow_iff_anisoNine : ChowGeneration 0 ↔ AnisoNine := by
  refine ⟨?_,fun h => chow_of_anisoNine h 0⟩
  intro h
  apply sectionGeneration_iff_anisoNine.mp
  intro F _ _ n hn a ha E _ g
  refine ⟨spans_one a g ha,?_⟩
  exact (spans_iff_degree_eq (k := 2) (u := doubleCut a g ha)
    (by simpa using doubleCut_codim a ha g)).mpr (h hn a ha g).2

#print axioms chow_iff_anisoNine
#print axioms sectionGeneration_iff_anisoNine
#print axioms sections_of_anisoNonsquare
#print axioms quadricInput_of_anisoNine
end Kap15.H4Coordinates.Cuts.Pencil
end
