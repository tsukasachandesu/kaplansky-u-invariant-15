import H4Eq8PencilAction
import H4EulerPolarFrame
import H4EulerVertical
import H4Work04ChernAvoid

/-! # Dilation on the projective parameter line, defined by pairs of sections -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open H4.LM H4.Generic.Cycles H4.Stacks433.Homogeneous H4.Stacks433.EulerGeometry
open H4.Work.T04.Hyperplane H4.Work.FlagProbe.Plane H4.Stacks433
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {T : Scheme.{0}}

theorem two_invertible (q : T ⟶ Spec (.of k)) (x : T) : IsUnit (2 : T.presheaf.stalk x) := by
  have : CharZero (T.residueField x) := charZero_of_injective_ringHom
    (Spec.preimage (T.fromSpecResidueField x ≫ₘ q)).hom.injective
  by_contra hn
  have eq : (T.residue x).hom 2 = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hn
  rw [map_ofNat] at eq
  exact two_ne_zero eq

/-- Double exactly one entry of a two-coordinate row. -/
def twiceAt (i : Fin 2) (s : Family T 1) : Family T 1 :=
  fun j x => if j = i then 2 * s j x else s j x

theorem twice_realize (k : Type) [Field k] [CharZero k] (i : Fin 2) :
    ∃ f : projectiveSpace k 1 ⟶ projectiveSpace k 1,
      f ≫ₘ projectiveMap k 1 = projectiveMap k 1 ∧
      ∀ {T : Scheme.{0}} (g : T ⟶ projectiveSpace k 1), Homogeneous.Same (twiceAt i (std g)) (std (g ≫ₘ f)) := by
  let X := projectiveSpace k 1
  let s := std (𝟙 X)
  let L := H4.Work.T04.asLine (H4.Work.T04.Hyperplane.bundle (𝟙 X))
  have sec (j : Fin 2) : L.IsSection (twiceAt i s j) := by
    have h : L.IsSection (s j) := std_regular _ _
    unfold twiceAt
    by_cases e : j = i
    · have hh : ∀ _ : Bool, L.IsSection (s j) := fun _ => h
      simpa only [e, ↓reduceIte, Fintype.sum_bool, two_mul] using
        (Polar.sum_sections (a := fun _ : Bool => s j) hh)
    · simpa only [if_neg e] using h
  have gen : Spans (twiceAt i s) := by
    intro x
    obtain ⟨j,hj⟩ := std_spans (𝟙 X) x
    refine ⟨j, ?_⟩
    unfold twiceAt
    split
    · exact (two_invertible (projectiveMap k 1) x).mul hj
    · exact hj
  obtain ⟨f,⟨hf,ef⟩,_⟩ := classify (projectiveMap k 1) sec gen
  refine ⟨f, hf, ?_⟩
  intro T g
  have r := ef.base g
  have e : Homogeneous.read g (twiceAt i s) = twiceAt i (Homogeneous.read g s) := by
    funext j x
    by_cases he : j = i <;> simp [Homogeneous.read, twiceAt, he, map_ofNat]
  rw [e, std_read, std_read, Category.comp_id] at r
  exact r

/-- The inverse is obtained by doubling the other coordinate. -/
theorem dilation (k : Type) [Field k] [CharZero k] :
    ∃ τ : projectiveSpace k 1 ⟶ projectiveSpace k 1, IsIso τ ∧
      τ ≫ₘ projectiveMap k 1 = projectiveMap k 1 ∧ zeroPoint ≫ₘ τ = zeroPoint ∧
      Homogeneous.Same (twiceAt 1 (std (𝟙 (projectiveSpace k 1)))) (std τ) := by
  let X := projectiveSpace k 1
  obtain ⟨f,hf,ef⟩ := twice_realize k 1
  obtain ⟨g,hg,eg⟩ := twice_realize k 0
  have F := ef (𝟙 X)
  have G := eg (𝟙 X)
  rw [Category.id_comp] at F G
  have exchange (i j : Fin 2) (h : i ≠ j) (s : Family X 1)
      (e : Homogeneous.Same (twiceAt i (std (𝟙 X))) s) :
      Homogeneous.Same (twiceAt j s) (std (𝟙 X)) := by
    intro x
    obtain ⟨u,hu⟩ := e.symm x
    refine ⟨u * (two_invertible (projectiveMap k 1) x).unit, fun l => ?_⟩
    have cases : l = i ∨ l = j := by omega
    simp only [twiceAt, hu, Units.val_mul, IsUnit.unit_spec]
    rcases cases with rfl|rfl
    · simp [h,mul_assoc]
    · simp [h.symm]; ring
  have fg : f ≫ₘ g = 𝟙 X := by
    apply Homogeneous.hom_ext
    · rw [Category.assoc,hg,hf,Category.id_comp]
    exact (eg f).symm.trans (exchange 1 0 (by decide) _ F)
  have gf : g ≫ₘ f = 𝟙 X := by
    apply Homogeneous.hom_ext
    · rw [Category.assoc,hf,hg,Category.id_comp]
    exact (ef g).symm.trans (exchange 0 1 (by decide) _ G)
  refine ⟨f, ⟨⟨g,fg,gf⟩⟩, hf, ?_, F⟩
  apply Homogeneous.hom_ext
  · rw [Category.assoc,hf]
  refine (ef zeroPoint).symm.trans ?_
  intro t
  have hy : std (zeroPoint (k := k)) 1 t = 0 := by
    by_contra bad
    have m := (nonvanishing (zeroPoint (k := k)) 1 t).mp ((spec_field_unit _ _).mpr bad)
    exact avoid_last k 0 (pointZero t) m
  refine ⟨1,fun j => ?_⟩
  fin_cases j <;> simp [twiceAt, hy]

#print axioms two_invertible
#print axioms twice_realize
#print axioms dilation

end H4.LM.Corrected.Pencil.Deformation
end
