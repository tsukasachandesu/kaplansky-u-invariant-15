import H4A4Descent
import H4D5Frames
import H4A4Separate

/-! # 閉埋め込みに沿った余接商の制限 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

namespace ClosedLift
open H4.LM.Bertini (Values)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {q : Y ⟶ Spec (.of k)} {d : Y ⟶ X} [IsClosedImmersion d]
    {g : Z ⟶ Y} {u : Z ⟶ X} {H : Line Z}

/-- 閉部分上の関数の芽を周囲の開集合上で持ち上げる。 -/
theorem lift_germ (d : Y ⟶ X) [IsClosedImmersion d] (O : Y.Opens)
    (v : Γ(Y,O)) (y : Y) (hy : y ∈ O) :
    ∃ (U : X.Opens) (f : Γ(X,U)) (h : d y ∈ U),
      Y.presheaf.germ (d ⁻¹ᵁ U) y h (d.app U f) = Y.presheaf.germ O y hy v := by
  obtain ⟨a,ha⟩ := d.stalkMap_surjective y (Y.presheaf.germ O y hy v)
  obtain ⟨U,h,f,rfl⟩ := X.presheaf.exists_germ_eq a
  exact ⟨U,f,h,by rw [d.germ_stalkMap_apply] at ha; exact ha⟩

def liftTest (d : Y ⟶ X) : Test X → Test Y
  | none => none
  | some ⟨U,f⟩ => some ⟨d ⁻¹ᵁ U,d.app U f⟩

variable (b : Direction q g H)

theorem lift_values (d : Y ⟶ X) [IsClosedImmersion d] (y : Y) (i : Test Y) :
    ∃ j : Test X, ∀ z : Z, g z = y →
      (Raw.ofDirection b).value (liftTest d j) z = (Raw.ofDirection b).value i z := by
  classical
  rcases i with _|⟨O,v⟩
  · exact ⟨none,fun _ _ => rfl⟩
  by_cases hy : y ∈ O
  · obtain ⟨U,f,h,hf⟩ := lift_germ d O v y hy
    refine ⟨some ⟨U,f⟩,fun z hz => ?_⟩
    subst y
    rw [liftTest,Raw.eval (Raw.ofDirection b) (d.app U f) z h,Raw.eval _ v z hy]
    unfold evaluate
    rw [hf]
  · refine ⟨some ⟨⊥,0⟩,fun z hz => ?_⟩
    subst y
    have hh : g z ∉ d ⁻¹ᵁ (⊥ : X.Opens) := fun e => e
    simp only [liftTest,Raw.value,dif_neg hh,dif_neg hy]

theorem restrict (base : d ≫ₘ p = q) (e : g ≫ₘ d = u) :
    ∃ a : Direction p u H, ∀ i : Test X,
      (Raw.ofDirection a).value i = (Raw.ofDirection b).value (liftTest d i) := by
  subst u
  have w : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    change d ≫ₘ p = q ≫ₘ Spec.map (𝟙 (CommRingCat.of k))
    rw [Spec.map_id,Category.comp_id,base]
  choose a ha using fun z => restrict_vector w g z (b.d z)
  have ev (U : X.Opens) (f : Γ(X,U)) (z : Z) (hz : (g ≫ₘ d) z ∈ U) :
      evaluate p (g ≫ₘ d) a U f z hz = evaluate q g b.d (d ⁻¹ᵁ U) (d.app U f) z hz :=
    ha z U f hz
  have onto : ∀ z, IsUnit (b.scalar z) ∨ ∃ (U : X.Opens) (f : Γ(X,U))
      (hz : (g ≫ₘ d) z ∈ U), IsUnit (evaluate p _ a U f z hz) := by
    intro z
    rcases b.onto z with h|⟨O,v,hy,hv⟩
    · exact Or.inl h
    obtain ⟨U,f,h,hf⟩ := lift_germ d O v _ hy
    refine Or.inr ⟨U,f,h,?_⟩
    rw [ev]
    unfold evaluate at hv ⊢
    rw [hf]
    exact hv
  refine ⟨⟨b.scalar,b.regular,a,?_,onto⟩,?_⟩
  · intro U f z hz
    obtain ⟨V,hv,m,t,ht⟩ := b.localForm _ (d.app U f) z hz
    exact ⟨V,hv,m,t,fun x h => by rw [ev]; exact ht x h⟩
  · rintro (_|⟨U,f⟩)
    · rfl
    funext z
    by_cases h : d (g z) ∈ U
    · rw [liftTest,Raw.eval (g:=g ≫ₘ d) _ f z h,Raw.eval (Raw.ofDirection b) (d.app U f) z h]
      exact ev U f z h
    · have h₁ : (g ≫ₘ d) z ∉ U := h
      have h₂ : g z ∉ d ⁻¹ᵁ U := h
      simp only [liftTest,Raw.value,dif_neg h₁,dif_neg h₂]

end ClosedLift
#print axioms ClosedLift.restrict

end H4.Stacks433.Cotangent
end
