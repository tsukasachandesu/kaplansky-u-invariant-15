import H4Eq8PrimeMotion
import H4DeformCorrespondence

/-! # Principalization with moving generic field points on every prime in the divisor sum -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
open H4.LM H4.LM.LogModel H4.Stacks433
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

/-- Use the ambient residue field as the field of a specified point on the closed source. -/
theorem closed_field_point {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] (y : Y) :
    ∃ v : Spec (X.residueField (i y)) ⟶ Y, SurjectiveOnStalks v ∧
      (∀ w, v w = y) ∧ v ≫ₘ i = X.fromSpecResidueField (i y) := by
  exact inverse_point i y _ rfl (residueBijectiveOfStalkSurjective i y (i.stalkMap_surjective y))

variable {k : Type} [Field k] [CharZero k] {P S T : Scheme.{0}} {p : P ⟶ Spec (.of k)}

/-- Start with the action on `V` and the initial support conditions only. The same marked
sequence supplies the final unit ideal, all compatible lifts, the prime lists and the field
points on the primes. No action on a prime as a scheme is required. -/
theorem principal_motion (V : Source p) (I : V.Y.IdealSheafData) (hn : NonzeroOnComponents I)
    (σ : V.Y ⟶ V.Y) [IsIso σ] (hs : σ ≫ₘ V.f = V.f) (hI : I.comap σ = I)
    (g : V.Y ⟶ T) (hg : σ ≫ₘ g = g) (d : V.Y ⟶ S) (τ : S ⟶ S) (hd : σ ≫ₘ d = d ≫ₘ τ)
    (drop : ∀ y ∈ I.support, g y ≠ g (genericPoint V.Y))
    {z : S} (hz : τ z = z) (zero : ∀ y ∈ I.support, d y = z)
    (a : S.presheaf.stalk z) (ha : ¬IsUnit a) (scale : fixedStalk hz a = 2 * a)
    (sp : d (genericPoint V.Y) ⤳ z) (hu : IsUnit (S.presheaf.stalkSpecializes sp a)) :
    let s := kollarPrincipalization k V.Y (V.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
    s.finalIdeal = ⊤ ∧ ∃ (l : TowerLift σ s.toBlowupSeq) (L : PrimeLists V s hn),
      ∀ i, ∀ e ∈ L.primes i,
        let W := level V s hn (i.val+1) i.isLt
        let x := e.c.i (genericPoint e.c.D.Y)
        let j := W.Y.fromSpecResidueField x
        let q := s.structMap (i.val+1) ≫ₘ g
        let f := l.map (i.val+1) i.isLt
        ∃ (n : ℕ) (ρ : W.Y.residueField x ⟶ W.Y.residueField x)
          (v : Spec (W.Y.residueField x) ⟶ e.c.D.Y), 0 < n ∧ IsIso ρ ∧ SurjectiveOnStalks v ∧
          (∀ w, v w = genericPoint e.c.D.Y) ∧ v ≫ₘ e.c.i = j ∧
          Spec.map ρ ≫ₘ j = j ≫ₘ homIter f n ∧ Spec.map ρ ≫ₘ j ≫ₘ q = j ≫ₘ q ∧
          ∃ (m : ℕ) (y : W.Y.residueField x), 0 < m ∧ y ≠ 0 ∧ ρ y = 2 ^ m * y ∧ ρ y ≠ y := by
  intro s
  have hf : σ ≫ₘ V.f ≫ₘ p = V.f ≫ₘ p := by rw [← Category.assoc, hs]
  obtain ⟨final, ⟨l⟩⟩ := principal_towerLift (V.f ≫ₘ p) I hn σ hf hI
  obtain ⟨L⟩ := prime_lists V s hn
  refine ⟨final, l, L, ?_⟩
  intro i e he W x j q f
  have := e.c.closed
  obtain ⟨v, hv, hvx, hvj⟩ := closed_field_point e.c.i (genericPoint e.c.D.Y)
  obtain ⟨n, ρ, pos, hρ, move⟩ :=
    prime_motion V s hn L i e l he g hg d τ hd drop hz zero a ha scale sp hu
  exact ⟨n, ρ, v, pos, hρ, hv, hvx, hvj, move⟩

#check principal_motion
#print axioms closed_field_point
#print axioms principal_motion

end H4.LM.Corrected.Pencil.Deformation
end
