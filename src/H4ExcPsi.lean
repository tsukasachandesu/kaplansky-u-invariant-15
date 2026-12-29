import H4ExcChart

/-!
# 例外因子から射影空間の直積への写像

例外因子 `Y` を中心 `Z` の座標近傍の上に制限し、斉次座標 `σ` で射影空間への写像を作る。
中心への写像と合わせて `Ψ : Y_U ⟶ ℙⁿ × Z_U` を得る。`Ψ` で第 j 標準開集合に入る点は
ブローアップの第 j 標準近傍に入る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hironaka Desingularization.Blowup
open H4.LM H4.LM.Bertini H4.LM.LogModel H4.Generic.Cycles
open H4.Stacks433.Homogeneous H4.Work.T04.Hyperplane
namespace H4.Stacks433.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (.of k)) (K : X.IdealSheafData)

/-- ブローアップ、例外因子の部分 `Y`、中心の部分 `Z`、`Y` から `Z` への射。
`Z` は中心の一部でよく、`Y` は `Z` の上にある例外因子の点をすべて含む。 -/
structure Data (X₁ Y Z : Scheme.{0}) where
  π : X₁ ⟶ X
  hπ : IsBlowupAlongIdealSheaf π K
  G : Gens (K.comap π)
  i : Y ⟶ X₁
  [ci : Mono i]
  ι : Z ⟶ X
  lift : ∀ {T : Scheme.{0}} (h : T ⟶ X₁) (z : T ⟶ Z), h ≫ₘ π = z ≫ₘ ι →
    ∃ y : T ⟶ Y, y ≫ₘ i = h
  [cι : IsClosedImmersion ι]
  hι : K ≤ ι.ker
  g : Y ⟶ Z
  hg : g ≫ₘ ι = i ≫ₘ π

attribute [instance] Data.ci Data.cι

namespace Data
variable {p K} {X₁ Y Z : Scheme.{0}} (D : Data K X₁ Y Z) {n : ℕ} (C : CentreChart p K n)

/-- 中心の座標近傍。 -/
def ZU : Z.Opens := D.ι ⁻¹ᵁ C.U
/-- 例外因子のうち中心の座標近傍の上にある部分。 -/
def YU : Y.Opens := D.g ⁻¹ᵁ D.ZU C
/-- 制限した射。 -/
def gU : (D.YU C).toScheme ⟶ (D.ZU C).toScheme := D.g ∣_ D.ZU C
/-- 中心の座標近傍の構造射。 -/
def base : (D.ZU C).toScheme ⟶ Spec (.of k) := (D.ZU C).ι ≫ₘ D.ι ≫ₘ p
/-- 射影空間との直積。 -/
abbrev P : Scheme.{0} := pullback (projectiveMap k n) (D.base C)
/-- 例外因子の部分からブローアップへの射。 -/
def sY : (D.YU C).toScheme ⟶ X₁ := (D.YU C).ι ≫ₘ D.i

theorem sY_π : D.sY C ≫ₘ D.π = D.gU C ≫ₘ (D.ZU C).ι ≫ₘ D.ι := by
  unfold sY gU
  rw [Category.assoc, ← D.hg, morphismRestrict_ι_assoc]
  rfl

theorem sY_mem (y : (D.YU C).toScheme) : D.sY C y ∈ D.π ⁻¹ᵁ C.U := by
  change D.π (D.sY C y) ∈ C.U
  rw [← Scheme.Hom.comp_apply, D.sY_π C, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact ((D.gU C) y).2

variable [IsIntegral X₁]

/-- 例外因子の部分の斉次座標。 -/
def σ : Family (D.YU C).toScheme n := read (D.sY C) (C.τ D.hπ D.G)

theorem σ_section (r : Fin (n + 1)) :
    ((idealLine D.G).pull (D.sY C)).IsSection (D.σ C r) :=
  (C.τ_section D.hπ D.G r).read _ (D.sY_mem C)

theorem σ_spans : Spans (D.σ C) := by
  intro y
  obtain ⟨r, hr⟩ := C.exists_mem_B D.hπ (D.sY_mem C y)
  exact ⟨r, (C.τ_unit_B D.hπ D.G hr).map _⟩

theorem exists_f : ∃ f : (D.YU C).toScheme ⟶ projectiveSpace k n,
    f ≫ₘ projectiveMap k n = D.gU C ≫ₘ D.base C ∧ Same (D.σ C) (std f) :=
  (classify (D.gU C ≫ₘ D.base C) (D.σ_section C) (D.σ_spans C)).exists

/-- 斉次座標が定める射影空間への射。 -/
def f : (D.YU C).toScheme ⟶ projectiveSpace k n := (D.exists_f C).choose

theorem f_base : D.f C ≫ₘ projectiveMap k n = D.gU C ≫ₘ D.base C :=
  (D.exists_f C).choose_spec.1

theorem f_same : Same (D.σ C) (std (D.f C)) := (D.exists_f C).choose_spec.2

/-- 射影空間との直積への射。 -/
def Ψ : (D.YU C).toScheme ⟶ D.P C := pullback.lift (D.f C) (D.gU C) (D.f_base C)

@[reassoc] theorem Ψ_fst : D.Ψ C ≫ₘ pullback.fst _ _ = D.f C := pullback.lift_fst ..
@[reassoc] theorem Ψ_snd : D.Ψ C ≫ₘ pullback.snd _ _ = D.gU C := pullback.lift_snd ..

/-- 直積の第 j 標準開集合。 -/
def W (j : Fin (n + 1)) : (D.P C).Opens :=
  patch (pullback.fst (projectiveMap k n) (D.base C)) j

omit [IsIntegral X₁] in
theorem W_iSup : iSup (D.W C) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨j, hj⟩ := exists_chart (pullback.fst (projectiveMap k n) (D.base C)) x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hj⟩

theorem σ_unit {j : Fin (n + 1)} {y : (D.YU C).toScheme} (hy : y ∈ D.Ψ C ⁻¹ᵁ D.W C j) :
    IsUnit (D.σ C j y) := by
  have h1 : y ∈ patch (D.f C) j := by
    change D.f C y ∈ (Segre.chart k j).opensRange
    rw [← D.Ψ_fst C, Scheme.Hom.comp_apply]
    exact hy
  obtain ⟨u, hu⟩ := D.f_same C y
  rw [hu j]
  exact u.isUnit.mul ((nonvanishing (D.f C) j y).mpr h1)

/-- `Ψ` で第 j 標準開集合に入る点は、ブローアップの第 j 標準近傍に入る。 -/
theorem Ψ_preimage {j : Fin (n + 1)} {y : (D.YU C).toScheme} (hy : y ∈ D.Ψ C ⁻¹ᵁ D.W C j) :
    D.sY C y ∈ (C.B D.hπ j).domain := by
  have u1 : IsUnit (C.τ D.hπ D.G j (D.sY C y)) :=
    isUnit_of_map_unit ((D.sY C).stalkMap y).hom _ (D.σ_unit C hy)
  obtain ⟨r, hr⟩ := C.exists_mem_B D.hπ (D.sY_mem C y)
  by_cases hrj : r = j
  · subst hrj; exact hr
  obtain ⟨w, hw⟩ := C.τ_on_B D.hπ D.G hr
  rw [hw j, CentreChart.ratio, if_neg (Ne.symm hrj)] at u1
  have u2 := isUnit_of_mul_isUnit_right u1
  have hb : D.sY C y ∈ X₁.basicOpen ((C.B D.hπ r).chart.coord (C.co j)) :=
    (X₁.mem_basicOpen _ _ hr).mpr u2
  exact basicOpen_le_domain D.hπ (C.co_mem r) (C.co_mem j) (fun e => hrj (C.co_inj e))
    (C.B D.hπ r) (C.B D.hπ j) (C.B_pullback D.hπ j) hb

#print axioms Ψ_preimage
end Data
end H4.Stacks433.Exceptional
end
