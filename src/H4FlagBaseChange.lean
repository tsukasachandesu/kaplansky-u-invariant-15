import H4ModEightSections

/-! The terminal scheme of the four restrictions is the base change of V
by the actual composite homomorphism of fields used in Indices. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Kap15.LowFlag
open H4.Generic H4Coordinates QuadricCycle.Chart H4Coordinates.Cuts.Pencil
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {K L : Type} [Field K] [Field L] {V Z : Scheme.{0}}

/-- Paste the affine base-change squares along the entire chart path. -/
theorem Along.base_change {p : K →+* L} {ds : List ℕ} {v : V ⟶ baseSpec K}
    {z : Z ⟶ baseSpec L} {r : Two V →+ Two Z} (h : Along p ds v z r) :
    ∃ j : Z ⟶ V, IsPullback j z v (Spec.map (CommRingCat.ofHom p)) := by
  induction h with
  | @nil F _ _ v =>
    change ∃ j, IsPullback j v v (Spec.map (𝟙 (CommRingCat.of F)))
    rw [Spec.map_id]
    exact ⟨_,IsPullback.id_horiz v⟩
  | @cons F E _ _ m b hb _ A B u w _ d q es s tail ih =>
    obtain ⟨j,hj⟩ := ih
    have e := hj.paste_horiz (nextBase_pullback b hb u)
    rw [← Spec.map_comp] at e
    exact ⟨_,e⟩

variable {f : K₀ →+* K} {a : Fin 16 → K}
  [hn : Fact (∀ t : Rat14 K, t^2 ≠ rad a + 0*t)] [IsIntegral (projective a)]

local instance chart16 : Fact (∀ t : ChartFrac K 13, t^2 ≠ radicand (m:=13) a + 0*t) := hn

theorem four_of_mod_two (h : AnisoModTwo) (p : H4Index.Indices f a) (ha : Aniso a)
    (v : V ⟶ Spec (.of K)) [GeometricallyIntegral v] [LocallyOfFiniteType v] [QuasiCompact v] :
    let q := p.g.comp (algebraMap K (Quad a))
    ∃ (Z : Scheme.{0}) (z : Z ⟶ baseSpec p.L) (j : Z ⟶ V) (s : Two V →+ Two Z),
      IsPullback j z v (Spec.map (CommRingCat.ofHom q)) ∧
      IsIntegral Z ∧ LocallyOfFiniteType z ∧ QuasiCompact z ∧
      Along q [16,14,12,10] v z s ∧ Function.Surjective s := by
  obtain ⟨d,Z,z,r,hz,hr,_,hs⟩ := restrictions p ha (quadricInput_of_modTwo h) v
  have allSteps : Along (p.g.comp (algebraMap K (Quad a))) [16,14,12,10] v z (r.comp d.map) :=
    .cons (m := 13) a (anisotropic_coeff_ne_zero a ha) d hr
  obtain ⟨j,hj⟩ := allSteps.base_change
  exact ⟨Z,z,j,_,hj,GeometricallyIntegral.isIntegral_of_subsingleton z,
    MorphismProperty.of_isPullback hj inferInstance,
    MorphismProperty.of_isPullback hj inferInstance,allSteps,hs⟩

#print axioms Along.base_change
#print axioms four_of_mod_two
end Kap15.LowFlag
end
