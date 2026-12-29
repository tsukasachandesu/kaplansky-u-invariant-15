import H4A3LocalFrames
import ResolutionCharZero.Charts.ExceptionalChart
import ResolutionCharZero.Charts.BlowupChartRules
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupExistence

/-!
# 例外因子の標準座標近傍の比較

正規交差中心に沿うブローアップの標準座標近傍 `B r` で第 `s` 座標が単元となる部分は、
近傍 `B s` に含まれる。ブローアップの普遍性で一意性を、引き戻しの性質で写像を得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hironaka Desingularization.Blowup
namespace H4.Stacks433.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {X X₁ : Scheme.{0}} {p : X ⟶ Spec (.of k)}
  {π : X₁ ⟶ X} {K : X.IdealSheafData} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)}

/-- 開集合への制限を、開部分スキームの大域切断として読む。 -/
def res {Y : Scheme.{0}} {V W : Y.Opens} (h : W ≤ V) : Γ(Y, V) →+* Γ(W.toScheme, ⊤) :=
  W.topIso.inv.hom.comp (Y.presheaf.map (homOfLE h).op).hom

theorem appTop_resLE {W : X₁.Opens} {V : X₁.Opens} (hV : V ≤ π ⁻¹ᵁ U) (hW : W ≤ V)
    (a : Γ(X, U)) :
    (π.resLE U W (hW.trans hV)).appTop.hom (U.topIso.inv.hom a) =
      res hW ((π.appLE U V hV).hom a) := by
  have e : (π.resLE U W (hW.trans hV)).appTop =
      U.topIso.hom ≫ₘ π.appLE U W (hW.trans hV) ≫ₘ W.topIso.inv :=
    Scheme.Hom.resLE_app_top π (hW.trans hV)
  rw [e]
  have h1 : U.topIso.hom.hom (U.topIso.inv.hom a) = a := by
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  change W.topIso.inv.hom ((π.appLE U W _).hom (U.topIso.hom.hom (U.topIso.inv.hom a))) = _
  rw [h1]
  unfold res
  rw [RingHom.comp_apply, ← Scheme.Hom.appLE_map π hV (homOfLE hW).op]
  rfl

theorem appTop_chart_coord (i : Fin m) :
    c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
      U.topIso.inv.hom (c.coord i) := by
  rw [EtaleChart.coord_def, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]

section
variable {r : Fin m} (s : Fin m) (B : BlowupChart π c S r) {W : X₁.Opens} (hW : W ≤ B.domain)
  (u : (Γ(W.toScheme, ⊤))ˣ) (hu : u.val = res hW (B.chart.coord s))

open Classical in
/-- 近傍 `B r` の座標で書いた、近傍 `B s` の座標。 -/
def vector : ULift.{0} (Fin m) → Γ(W.toScheme, ⊤) := fun i =>
  if i.down ∈ S ∧ i.down ≠ s then
    (if i.down = r then (u⁻¹).val else res hW (B.chart.coord i.down) * (u⁻¹).val)
  else if i.down = s then res hW (B.chart.coord s) * res hW (B.chart.coord r)
  else res hW (B.chart.coord i.down)

/-- 第 `s` 座標が単元の部分から座標空間への写像。 -/
def toSpace : W.toScheme ⟶ affineSpaceOver k m :=
  AffineSpace.homOfVector (W.ι ≫ₘ π ≫ₘ p) (vector s B hW u)

include hu in
theorem toSpace_subst (hr : r ∈ S) (hs : s ∈ S) (hrs : r ≠ s) :
    toSpace s B hW u ≫ₘ substMap k m S s =
      π.resLE U W (hW.trans B.domain_le) ≫ₘ c.map := by
  classical
  apply AffineSpace.hom_ext
  · change toSpace s B hW u ≫ₘ substMap k m S s ≫ₘ affineSpaceStruct k m =
      π.resLE U W (hW.trans B.domain_le) ≫ₘ c.map ≫ₘ affineSpaceStruct k m
    rw [substMap_comp_struct, c.comp_struct, toSpace, AffineSpace.homOfVector_over,
      Scheme.Hom.resLE_comp_ι_assoc]
  intro i
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  change (toSpace s B hW u).appTop.hom ((substMap k m S s).appTop.hom _) =
    (π.resLE U W (hW.trans B.domain_le)).appTop.hom (c.map.appTop.hom _)
  rw [substMap_appTop_coord]
  obtain ⟨i⟩ := i
  rw [appTop_chart_coord, appTop_resLE B.domain_le hW]
  have hv (j : Fin m) : (toSpace s B hW u).appTop.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) = vector s B hW u (ULift.up j) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have us : res hW (B.chart.coord s) * (u⁻¹).val = 1 := by rw [← hu, Units.mul_inv]
  have vs : vector s B hW u (ULift.up s) =
      res hW (B.chart.coord s) * res hW (B.chart.coord r) := by
    simp [vector]
  by_cases hi : i ∈ S ∧ i ≠ s
  · rw [if_pos hi, map_mul, hv, hv, vs]
    by_cases hir : i = r
    · subst hir
      have e : vector s B hW u (ULift.up i) = (u⁻¹).val := by simp [vector, hi]
      rw [e, BlowupChart.appLE_coord_self]
      calc (u⁻¹).val * (res hW (B.chart.coord s) * res hW (B.chart.coord i))
          = (res hW (B.chart.coord s) * (u⁻¹).val) * res hW (B.chart.coord i) := by ring
        _ = _ := by rw [us, one_mul]
    · have e : vector s B hW u (ULift.up i) = res hW (B.chart.coord i) * (u⁻¹).val := by
        simp [vector, hi, hir]
      rw [e, BlowupChart.appLE_coord_of_mem B i hi.1 hir, map_mul]
      calc res hW (B.chart.coord i) * (u⁻¹).val *
            (res hW (B.chart.coord s) * res hW (B.chart.coord r))
          = res hW (B.chart.coord i) * (res hW (B.chart.coord s) * (u⁻¹).val) *
            res hW (B.chart.coord r) := by ring
        _ = _ := by rw [us, mul_one]
  · rw [if_neg hi, hv]
    by_cases his : i = s
    · subst his
      rw [vs, BlowupChart.appLE_coord_of_mem B i hs (Ne.symm hrs), map_mul]
    · have hiS : i ∉ S := fun h => hi ⟨h, his⟩
      have e : vector s B hW u (ULift.up i) = res hW (B.chart.coord i) := by
        simp [vector, hiS, his]
      rw [e, BlowupChart.appLE_coord_of_not_mem B i hiS]
end

/-- 標準近傍 `B r` で第 `s` 座標が単元となる部分は標準近傍 `B s` に含まれる。 -/
theorem basicOpen_le_domain (hπ : IsBlowupAlongIdealSheaf π K) {r s : Fin m}
    (hr : r ∈ S) (hs : s ∈ S) (hrs : r ≠ s) (B : BlowupChart π c S r) (C : BlowupChart π c S s)
    (hC : IsPullback C.chart.map (π.resLE U C.domain C.domain_le) (substMap k m S s) c.map) :
    X₁.basicOpen (B.chart.coord s) ≤ C.domain := by
  let W := X₁.basicOpen (B.chart.coord s)
  have hW : W ≤ B.domain := X₁.basicOpen_le _
  have unit : IsUnit (res hW (B.chart.coord s)) := by
    unfold res
    rw [RingHom.comp_apply]
    exact (X₁.toRingedSpace.isUnit_res_basicOpen (B.chart.coord s)).map _
  let u := unit.unit
  have eq := toSpace_subst s B hW u rfl hr hs hrs
  let h := hC.lift (toSpace s B hW u) (π.resLE U W (hW.trans B.domain_le)) eq
  have hl : h ≫ₘ π.resLE U C.domain C.domain_le = π.resLE U W (hW.trans B.domain_le) :=
    hC.lift_snd _ _ _
  have cart : IsLocallyGeneratedByNonZeroDivisor (K.comap (W.ι ≫ₘ π)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact hπ.1.comap_of_isOpenImmersion W.ι
  have e : h ≫ₘ C.domain.ι = W.ι := by
    apply hπ.hom_ext cart
    · rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι π C.domain_le, ← Category.assoc, hl,
        Scheme.Hom.resLE_comp_ι]
    · rfl
  intro x hx
  have h2 : (h ≫ₘ C.domain.ι) ⟨x, hx⟩ = x := by rw [e]; rfl
  rw [Scheme.Hom.comp_apply] at h2
  rw [← h2]
  exact (h ⟨x, hx⟩).2

end H4.Stacks433.Exceptional
end
