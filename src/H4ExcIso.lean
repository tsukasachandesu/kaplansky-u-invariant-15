import H4ExcInverse

/-!
# 例外因子と射影空間の直積の同型

`Φ` と `Ψ` が第 j 標準開集合の上で互いに逆であることを示し、標的での局所性から
`Ψ : Y_U ⟶ ℙⁿ × Z_U` が同型であることを得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hironaka Desingularization.Blowup
open H4.LM H4.LM.Bertini H4.LM.LogModel H4.Generic.Cycles
open H4.Stacks433.Homogeneous H4.Work.T04.Hyperplane H4.LM.Segre
namespace H4.Stacks433.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)} {K : X.IdealSheafData}

namespace CentreChart
variable {n : ℕ} (C : CentreChart p K n) {X₁ : Scheme.{0}} {π : X₁ ⟶ X}
  (hπ : IsBlowupAlongIdealSheaf π K)

/-- 標準近傍の座標で、標準近傍の上の座標の写像が一致する。 -/
theorem chart_map_ext (j : Fin (n + 1)) {T : Scheme.{0}} (a b : T ⟶ (C.B hπ j).domain.toScheme)
    (hres : a ≫ₘ π.resLE C.U _ (C.B hπ j).domain_le = b ≫ₘ π.resLE C.U _ (C.B hπ j).domain_le)
    (hco : ∀ r, r ≠ j →
      a.appTop.hom ((C.B hπ j).chart.map.appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (C.co r)))) =
      b.appTop.hom ((C.B hπ j).chart.map.appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (C.co r))))) :
    a ≫ₘ (C.B hπ j).chart.map = b ≫ₘ (C.B hπ j).chart.map := by
  have w := (C.B_pullback hπ j).w
  apply AffineSpace.hom_ext
  · change a ≫ₘ (C.B hπ j).chart.map ≫ₘ affineSpaceStruct k C.m =
      b ≫ₘ (C.B hπ j).chart.map ≫ₘ affineSpaceStruct k C.m
    rw [← substMap_comp_struct k C.m C.S (C.co j), ← Category.assoc (C.B hπ j).chart.map, w]
    simp only [← Category.assoc]
    rw [hres]
  intro t
  obtain ⟨t⟩ := t
  by_cases ht : t ∈ C.S ∧ t ≠ C.co j
  · obtain ⟨r, rfl⟩ := C.exists_co ht.1
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    exact hco r (fun e => ht.2 (congrArg C.co e))
  · have e : (C.B hπ j).chart.map.appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up t)) =
        (C.B hπ j).chart.map.appTop.hom ((substMap k C.m C.S (C.co j)).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up t))) := by
      rw [substMap_appTop_coord, if_neg ht]
    have hw' : a ≫ₘ (C.B hπ j).chart.map ≫ₘ substMap k C.m C.S (C.co j) =
        b ≫ₘ (C.B hπ j).chart.map ≫ₘ substMap k C.m C.S (C.co j) := by
      rw [w, ← Category.assoc, hres, Category.assoc]
    have h2 := congrArg (fun f => f.appTop.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up t))) hw'
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    change a.appTop.hom ((C.B hπ j).chart.map.appTop.hom _) =
      b.appTop.hom ((C.B hπ j).chart.map.appTop.hom _)
    rw [e]
    exact h2

theorem chart_coord_eq (j r : Fin (n + 1)) :
    (C.B hπ j).chart.map.appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (C.co r))) =
      (C.B hπ j).domain.topIso.inv.hom ((C.B hπ j).chart.coord (C.co r)) := by
  rw [EtaleChart.coord_def, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]

variable [IsIntegral X₁] (G : Gens (K.comap π))

/-- 標準近傍の上で、斉次座標は近傍の座標の行と同じ点を表す。 -/
theorem τ_same_B (j : Fin (n + 1)) :
    Same (read (C.B hπ j).domain.ι (C.τ hπ G))
      (Homogeneous.row (fun r => (C.B hπ j).domain.topIso.inv.hom (C.ratio hπ j r))) := by
  intro y
  have hy : (C.B hπ j).domain.ι y ∈ (C.B hπ j).domain := y.2
  obtain ⟨w, hw⟩ := C.τ_on_B hπ G hy
  refine ⟨Units.map ((C.B hπ j).domain.ι.stalkMap y).hom w, fun r => ?_⟩
  change ((C.B hπ j).domain.ι.stalkMap y).hom (C.τ hπ G r ((C.B hπ j).domain.ι y)) = _
  rw [hw r, map_mul, ι_germ]
  rfl

end CentreChart

namespace Data
variable {X₁ Y Z : Scheme.{0}} (D : Data K X₁ Y Z) {n : ℕ} (C : CentreChart p K n)
  [IsIntegral X₁]

theorem Φx_same (j : Fin (n + 1)) :
    Same (read (D.Φx C j) (C.τ D.hπ D.G)) (Homogeneous.row (D.T C j)) := by
  have h := (C.τ_same_B D.hπ D.G j).base (D.Φd C j)
  rw [← read_comp, read_row] at h
  have e : (fun r => (D.Φd C j).appTop.hom
      ((C.B D.hπ j).domain.topIso.inv.hom (C.ratio D.hπ j r))) = D.T C j := by
    funext r
    by_cases hr : r = j
    · subst hr
      rw [CentreChart.ratio, if_pos rfl, map_one, map_one, T_self]
    · rw [CentreChart.ratio, if_neg hr, ← C.chart_coord_eq D.hπ j r, ← CommRingCat.comp_apply,
        ← Scheme.Hom.comp_appTop, Φd_chart]
      change (D.α C j).appTop.hom _ = _
      rw [α, AffineSpace.homOfVector_appTop_coord, vec_co _ _ _ _ hr]
  rw [e] at h
  exact h

theorem ΦU_gU (j : Fin (n + 1)) :
    D.ΦU C j ≫ₘ D.gU C = (D.W C j).ι ≫ₘ pullback.snd (projectiveMap k n) (D.base C) := by
  rw [← cancel_mono ((D.ZU C).ι ≫ₘ D.ι), Category.assoc, ← D.sY_π C, ← Category.assoc, ΦU_sY,
    Φx_π, Category.assoc]

/-- `Φ` に `Ψ` を続けると第 j 標準開集合の包含になる。 -/
theorem ΦU_Ψ (j : Fin (n + 1)) : D.ΦU C j ≫ₘ D.Ψ C = (D.W C j).ι := by
  apply pullback.hom_ext
  · rw [Category.assoc, Ψ_fst]
    apply Homogeneous.hom_ext
    · rw [Category.assoc, f_base, ← Category.assoc, ΦU_gU, Category.assoc, Category.assoc,
        pullback.condition]
    · rw [← std_read, ← D.aj_chart C j]
      refine Same.trans ?_ (chart_row (D.aj C j)).symm
      have h1 := (D.f_same C).base (D.ΦU C j)
      rw [σ, ← read_comp, ΦU_sY] at h1
      exact h1.symm.trans (D.Φx_same C j)
  · rw [Category.assoc, Ψ_snd, ΦU_gU]

/-- `Ψ` の第 j 標準開集合への制限。 -/
abbrev ψ (j : Fin (n + 1)) := D.Ψ C ∣_ D.W C j

/-- 逆写像。 -/
def Φ (j : Fin (n + 1)) : (D.W C j).toScheme ⟶ (D.Ψ C ⁻¹ᵁ D.W C j).toScheme :=
  IsOpenImmersion.lift (D.Ψ C ⁻¹ᵁ D.W C j).ι (D.ΦU C j) (by
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨D.ΦU C j w, ?_⟩, rfl⟩
    change D.Ψ C (D.ΦU C j w) ∈ D.W C j
    rw [← Scheme.Hom.comp_apply, ΦU_Ψ]
    exact w.2)

@[reassoc] theorem Φ_ι (j : Fin (n + 1)) : D.Φ C j ≫ₘ (D.Ψ C ⁻¹ᵁ D.W C j).ι = D.ΦU C j :=
  IsOpenImmersion.lift_fac _ _ _

theorem Φ_ψ (j : Fin (n + 1)) : D.Φ C j ≫ₘ D.ψ C j = 𝟙 _ := by
  rw [← cancel_mono (D.W C j).ι, Category.assoc, morphismRestrict_ι, Φ_ι_assoc, ΦU_Ψ,
    Category.id_comp]

/-- 例外因子の部分から標準近傍への射。 -/
def κ (j : Fin (n + 1)) : (D.Ψ C ⁻¹ᵁ D.W C j).toScheme ⟶ (C.B D.hπ j).domain.toScheme :=
  IsOpenImmersion.lift (C.B D.hπ j).domain.ι ((D.Ψ C ⁻¹ᵁ D.W C j).ι ≫ₘ D.sY C) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨_, D.Ψ_preimage C y.2⟩, rfl⟩)

@[reassoc] theorem κ_ι (j : Fin (n + 1)) :
    D.κ C j ≫ₘ (C.B D.hπ j).domain.ι = (D.Ψ C ⁻¹ᵁ D.W C j).ι ≫ₘ D.sY C :=
  IsOpenImmersion.lift_fac _ _ _

theorem ψ_res (j : Fin (n + 1)) :
    D.ψ C j ≫ₘ D.Φd C j ≫ₘ D.π.resLE C.U _ (C.B D.hπ j).domain_le =
      D.κ C j ≫ₘ D.π.resLE C.U _ (C.B D.hπ j).domain_le := by
  rw [← cancel_mono C.U.ι]
  simp only [Category.assoc]
  rw [Φd_res_assoc, βU, Category.assoc, Category.assoc, ιU_ι, Scheme.Hom.resLE_comp_ι, κ_ι_assoc,
    D.sY_π C, ← Category.assoc (D.ψ C j), morphismRestrict_ι, Category.assoc, Ψ_snd_assoc]

theorem ψ_coords (j : Fin (n + 1)) :
    (fun r => (D.κ C j).appTop.hom ((C.B D.hπ j).domain.topIso.inv.hom (C.ratio D.hπ j r))) =
      fun r => (D.ψ C j).appTop.hom (D.T C j r) := by
  refine row_eq_of_same ?_ j ?_ ?_
  · have h1 := (C.τ_same_B D.hπ D.G j).base (D.κ C j)
    rw [← read_comp, κ_ι, read_comp, read_row] at h1
    have h2 := (D.f_same C).base (D.Ψ C ⁻¹ᵁ D.W C j).ι
    rw [std_read] at h2
    have e : (D.Ψ C ⁻¹ᵁ D.W C j).ι ≫ₘ D.f C = (D.ψ C j ≫ₘ D.aj C j) ≫ₘ Segre.chart k j := by
      rw [Category.assoc, aj_chart, ← Category.assoc, morphismRestrict_ι, Category.assoc, Ψ_fst]
    rw [e] at h2
    have h3 := chart_row (D.ψ C j ≫ₘ D.aj C j)
    have e3 : Segre.coord (D.ψ C j ≫ₘ D.aj C j) = fun r => (D.ψ C j).appTop.hom (D.T C j r) := by
      funext r
      rw [Segre.coord_comp]
      rfl
    rw [e3] at h3
    exact h1.symm.trans (h2.trans h3)
  · rw [CentreChart.ratio, if_pos rfl, map_one, map_one]
  · rw [T_self, map_one]

instance sY_mono : Mono (D.sY C) := by unfold sY; infer_instance

theorem ψ_Φ (j : Fin (n + 1)) : D.ψ C j ≫ₘ D.Φ C j = 𝟙 _ := by
  rw [← cancel_mono ((D.Ψ C ⁻¹ᵁ D.W C j).ι ≫ₘ D.sY C), Category.id_comp, Category.assoc,
    Φ_ι_assoc, ΦU_sY, Φx, ← κ_ι, ← Category.assoc]
  congr 1
  apply (C.B_pullback D.hπ j).hom_ext
  · apply C.chart_map_ext D.hπ j
    · rw [Category.assoc, ψ_res]
    · intro r hr
      have e1 : (D.ψ C j ≫ₘ D.Φd C j).appTop.hom ((C.B D.hπ j).chart.map.appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (C.co r)))) =
          (D.ψ C j).appTop.hom ((D.α C j).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (C.co r)))) := by
        rw [← D.Φd_chart C j]
        simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [e1, α, AffineSpace.homOfVector_appTop_coord, vec_co _ _ _ _ hr, C.chart_coord_eq D.hπ j r]
      have := congrFun (D.ψ_coords C j) r
      rw [CentreChart.ratio, if_neg hr] at this
      exact this.symm
  · rw [Category.assoc, ψ_res]

instance ψ_iso (j : Fin (n + 1)) : IsIso (D.ψ C j) := ⟨⟨D.Φ C j, D.ψ_Φ C j, D.Φ_ψ C j⟩⟩

/-- 例外因子は中心の座標近傍の上で射影空間との直積に同型。 -/
theorem Ψ_iso : IsIso (D.Ψ C) :=
  (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (f := D.Ψ C) (D.W C) (D.W_iSup C)).mpr (fun j => D.ψ_iso C j)

#print axioms Ψ_iso
end Data
end H4.Stacks433.Exceptional
end
