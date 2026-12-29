import H4SeedGrComparison

/-! # 大域切断の零点による閉埋め込みの判定 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.Work.T05.Plucker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X Y : Scheme.{0}} {J : Type}

theorem closed_zero (f : Y ⟶ X) (r : J → Γ(X, ⊤))
    (hf : ∀ i, f.appTop.hom (r i) = 0)
    (test : ∀ {T : Scheme.{0}} (z : T ⟶ X), (∀ i, z.appTop.hom (r i) = 0) →
      ∃! y : T ⟶ Y, (y ≫ f) = z) : IsClosedImmersion f := by
  let a := AffineSpace.homOfVector (𝟙 X) r
  let b := AffineSpace.homOfVector (𝟙 X) (0 : J → Γ(X, ⊤))
  let p := (𝔸(J; X) ↘ X)
  have ha : (a ≫ p) = 𝟙 X := AffineSpace.homOfVector_over _ _
  have hb : (b ≫ p) = 𝟙 X := AffineSpace.homOfVector_over _ _
  have : IsClosedImmersion (a ≫ p) := by rw [ha]; infer_instance
  have : IsClosedImmersion a := IsClosedImmersion.of_comp a p
  have ac (i : J) : a.appTop.hom (AffineSpace.coord X i) = r i :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have bc (i : J) : b.appTop.hom (AffineSpace.coord X i) = 0 :=
    AffineSpace.homOfVector_appTop_coord (𝟙 X) (0 : J → Γ(X, ⊤)) i
  have eq : (f ≫ a) = (f ≫ b) := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc,Category.assoc,ha,hb]
    · intro i
      rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,CommRingCat.comp_apply]
      exact ((congrArg f.appTop.hom (ac i)).trans (hf i)).trans
        ((congrArg f.appTop.hom (bc i)).trans (map_zero _)).symm
  have sq : IsPullback f f a b := by
    refine IsPullback.mk' eq ?_ ?_
    · intro T u v h _
      have ht (i : J) : (u ≫ f).appTop.hom (r i) = 0 := by
        rw [Scheme.Hom.comp_appTop]
        exact (congrArg u.appTop.hom (hf i)).trans (map_zero _)
      exact (test (u ≫ f) ht).unique rfl h.symm
    · intro T u v h
      have e : u = v := by
        have h' := congrArg (fun w => w ≫ p) h
        simpa only [Category.assoc,ha,hb,Category.comp_id] using h'
      have ht (i : J) : u.appTop.hom (r i) = 0 := by
        have he := congrArg (fun w : T ⟶ 𝔸(J; X) =>
          w.appTop.hom (AffineSpace.coord X i)) h
        rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at he
        exact (congrArg u.appTop.hom (ac i).symm).trans
          (he.trans ((congrArg v.appTop.hom (bc i)).trans (map_zero _)))
      obtain ⟨y,hy,_⟩ := test u ht
      exact ⟨y,hy,hy.trans e⟩
  exact MorphismProperty.of_isPullback sq (inferInstanceAs (IsClosedImmersion a))

#print axioms closed_zero
end H4.Work.T05.Plucker
end
