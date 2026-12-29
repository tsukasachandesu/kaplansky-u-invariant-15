import H4EulerSpreadClass
import H4EulerSpreadEquations

/-! # 任意の基底変換後の射影束の間の閉埋め込み -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Work.T06 Hironaka H4.Stacks433.Cotangent H4.Stacks433.Cotangent.ClosedLift
variable {ι : Type} {φ : k →+* K} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of K)}
    {d : Y ⟶ X} [IsPreimmersion d] [Flat d]
    {s : P ⟶ Spec (.of k)} {t : V ⟶ Spec (.of K)} {i : P ⟶ X} {e : V ⟶ Y} {j : V ⟶ P}
open scoped Classical
variable {A : Projectivization p s i} {B : Projectivization q t e} (C : Image A B d j)
variable (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))
    (b : Parameters k φ ι)
variable {W Z : Scheme.{0}} {F : W ⟶ V}
    {r : T ⟶ A.space.Y} {π : T ⟶ W} {l : Z ⟶ B.space.Y} {ρ : Z ⟶ W}
    (α : IsPullback r π A.space.f (F ≫ₘ j)) (β : IsPullback l ρ B.space.f F)

include α β base b in
theorem Image.cut :
    ∃ g : Z ⟶ T, IsClosedImmersion g ∧ g ≫ₘ π = ρ ∧ g ≫ₘ r = l ≫ₘ C.r ∧
      ∃ σ : ι → Bertini.Values T, (∀ i, (A.hyperplane.pull r).IsSection (σ i)) ∧
        IsZeroScheme g σ := by
  have eq : (l ≫ₘ C.r) ≫ₘ A.space.f = ρ ≫ₘ F ≫ₘ j := by rw [Category.assoc,C.proj,β.w_assoc]
  let g := α.lift _ _ eq
  have gr : g ≫ₘ r = l ≫ₘ C.r := α.lift_fst _ _ _
  have gp : g ≫ₘ π = ρ := α.lift_snd _ _ _
  have mono : Mono g := by
    constructor
    intro D u v he
    have hρ : u ≫ₘ ρ = v ≫ₘ ρ := by rw [← gp,← Category.assoc,he,Category.assoc]
    refine β.hom_ext (C.ext ?_ ?_) hρ
    · rw [Category.assoc,Category.assoc,β.w,← Category.assoc,hρ,Category.assoc]
    · rw [Category.assoc,Category.assoc,← gr,← Category.assoc,he,Category.assoc]
  have : IsProper ρ := MorphismProperty.of_isPullback β inferInstance
  have : IsProper π := MorphismProperty.of_isPullback α inferInstance
  have : IsProper (g ≫ₘ π) := by rw [gp]; infer_instance
  have closed := (IsClosedImmersion.iff_isProper_and_mono g).mpr ⟨IsProper.of_comp g π,mono⟩
  obtain ⟨σ,hσ,test⟩ := C.defining base b (π ≫ₘ F) r (by rw [α.w,Category.assoc])
  refine ⟨g,closed,gp,gr,σ,hσ,?_⟩
  intro D u
  rw [← test]
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨v ≫ₘ l,?_,?_⟩
    · rw [Category.assoc,β.w,Category.assoc v g,← Category.assoc g,gp]
    · rw [Category.assoc,Category.assoc v g,gr]
  · rintro ⟨v,hv,hr⟩
    have e : v ≫ₘ B.space.f = (u ≫ₘ π) ≫ₘ F := by rw [hv,Category.assoc]
    refine ⟨β.lift _ _ e,α.hom_ext ?_ ?_⟩
    · rw [Category.assoc,gr,← Category.assoc,β.lift_fst,hr]
    · rw [Category.assoc,gp,β.lift_snd]

#print axioms Image.cut

end H4.Stacks433.EulerGeometry.Spread
end
