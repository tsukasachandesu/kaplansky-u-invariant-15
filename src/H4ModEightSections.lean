import H4AnisoNine

/-! For the restriction to the quadric function field the coefficient
of the target is 8. It is enough to vanish modulo two on the affine
chart. No comparison theorem or pushforward along field extensions is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Kap15.H4Coordinates.Cuts.Pencil
open QuadricCycle.Chart H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false

/-- Apply exactness of reduction three times in the same degree. -/
theorem mod_eight_of_mod_two {T : Scheme.{0}} (g : UniformCovers T)
    (h : AffineTwoZeroAt 2 T) : AffineTwoZeroAt 8 T := by
  have step (a : CH T 0) (ha : a ∈ degree T 0 2) :
      ∃ b : CH T 0, b ∈ degree T 0 2 ∧ a = (2 : ℤ) • b := by
    apply (reduce_exact_degree g 2 a ha).mp
    obtain ⟨z,hz,rfl⟩ := ha
    change cl 2 z ∈ (⊥ : AddSubgroup (CH T 2))
    exact Low.of_primes _ z fun t ht => h t (hz t ht)
  intro y hy
  have hm : prime 0 y ∈ degree T 0 2 :=
    ⟨_,Low.single_hom (k := 2) (by simpa using hy),rfl⟩
  obtain ⟨a,ha,e⟩ := step _ hm
  obtain ⟨b,hb,f⟩ := step _ ha
  obtain ⟨c,_,i⟩ := step _ hb
  change reduce 8 (prime 0 y) = 0
  apply (reduce_exact 8 _).mpr
  refine ⟨c,?_⟩
  rw [e,f,i,smul_smul,smul_smul]
  norm_num

/-- Only the mod-2 degree subgroup for anisotropic homogeneous forms of
rank eight and nonsquare determinant remains in this sufficient condition. -/
def AnisoModTwo : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (c : K) (b : Fin 7 → K),
    Aniso (Stereo.coeff c b) → ¬ IsSquare (c * ∏ i, b i) →
    degree (Spec (.of (Model c b))) 2 2 = ⊥

theorem seven_mod_eight (h : AnisoModTwo) : SevenNonsquareAt 8 := by
  intro K _ _ c b hb hd
  have hc : c ≠ 0 := by rintro rfl; exact hd (by simp)
  have hn := anisotropic_coeff_ne_zero b hb
  by_cases ha : Aniso (Stereo.coeff c b)
  · have := (factorial c b hn).1
    let v := Spec.map (CommRingCat.ofHom (algebraMap K (Model c b)))
    have : LocallyOfFiniteType v := by
      unfold v
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    apply mod_eight_of_mod_two (uniform_of_dimension_formula (Low.graded_of_finiteType v))
    intro y hy
    have hm : prime 2 y ∈ degree _ 2 2 := ⟨_,Low.single_hom (k := 2) (by simpa using hy),rfl⟩
    rw [h c b ha hd] at hm
    exact hm
  · exact AffineTwoZero.at_coeff (model_of_isotropic c hc b hn ha) 8

theorem quadricInput_of_modTwo (h : AnisoModTwo) : LowFlag.QuadricInput := by
  intro K _ _ m hr a ha
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ m by omega)
  have := projectBase_geometricallyIntegral a ha
  have := GeometricallyIntegral.isIntegral_of_subsingleton (projectBase a)
  intro W _ w
  let g : Spec (.of W.functionField) ⟶ Spec (.of K) := eta W ≫ₛ w
  let := (Spec.preimage g).hom.toAlgebra
  have : CharZero W.functionField :=
    charZero_of_injective_algebraMap (algebraMap K W.functionField).injective
  have hn := ext_ne a g ha
  have hz := from_nine (nine_of_seven_at (seven_mod_eight h)) k (extForm a g 0) (hn 0)
    (tail (extForm a g)) (fun i => hn i.succ)
  have aff := affineTwo_of_equiv (chartEquiv (extForm a g)).toRingEquiv hz
  have gen := spans_of_affine_at a g ha (boundary_square a g ha) aff
  exact generated_of_spans_at w (projectBase a) (doubleCut_codim a ha g)
    (doubleCut_avoids a ha g) gen

#print axioms mod_eight_of_mod_two
#print axioms quadricInput_of_modTwo
end Kap15.H4Coordinates.Cuts.Pencil
end
