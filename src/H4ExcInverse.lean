import H4ExcPsi

/-!
# 第 j 標準開集合からの逆写像

`ℙⁿ × Z_U` の第 j 標準開集合 `W j` から、ブローアップの第 j 標準近傍を経て例外因子へ
戻る写像 `Φ` を作る。座標は、中心の外の座標を中心から、中心の座標を斉次座標の比から、
第 j 座標を 0 として与える。`Φ` を `Ψ` に続けると `W j` の包含になる。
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

/- ## 茎と切断の補題 -/

theorem ι_germ {T : Scheme.{0}} (U : T.Opens) (x : U.toScheme) (hx : U.ι x ∈ U) (a : Γ(T, U)) :
    (U.ι.stalkMap x).hom (T.presheaf.germ U (U.ι x) hx a) =
      U.toScheme.presheaf.germ ⊤ x trivial (U.topIso.inv.hom a) := by
  rw [Scheme.Hom.germ_stalkMap_apply]
  rw [← U.toScheme.presheaf.germ_res_apply (homOfLE le_top) x]
  congr 1
  rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_app_self, ← CommRingCat.comp_apply]
  change _ = (T.presheaf.map _ ≫ T.presheaf.map _).hom a
  rw [← Functor.map_comp]
  rfl
  exact hx

theorem read_row {n : ℕ} {T T' : Scheme.{0}} (h : T ⟶ T') (a : Fin (n + 1) → Γ(T', ⊤)) :
    read h (Homogeneous.row a) = Homogeneous.row (fun r => h.appTop.hom (a r)) := by
  funext r x
  exact Scheme.Hom.germ_stalkMap_apply h ⊤ x trivial (a r)

theorem row_eq_of_same {n : ℕ} {T : Scheme.{0}} {a b : Fin (n + 1) → Γ(T, ⊤)}
    (h : Same (Homogeneous.row a) (Homogeneous.row b)) (j : Fin (n + 1)) (ha : a j = 1)
    (hb : b j = 1) : a = b := by
  funext r
  refine TopCat.Presheaf.section_ext T.sheaf ⊤ (a r) (b r) (fun x _ => ?_)
  obtain ⟨u, hu⟩ := h x
  have e := hu j
  simp only [Homogeneous.row, ha, hb, map_one, mul_one] at e
  have e2 := hu r
  simp only [Homogeneous.row] at e2
  rw [← e, one_mul] at e2
  exact e2

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)} {K : X.IdealSheafData}

theorem comap_ker_comp {Z T : Scheme.{0}} (ι : Z ⟶ X) (h : T ⟶ Z) :
    ι.ker.comap (h ≫ₘ ι) = ⊥ := by
  rw [Scheme.IdealSheafData.comap_comp]
  have h1 : ι.ker.comap ι ≤ ⊥ :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mp (by rw [Scheme.IdealSheafData.map_bot])
  refine le_bot_iff.mp ((Scheme.IdealSheafData.comap_mono h h1).trans ?_)
  exact Scheme.IdealSheafData.le_map_iff_comap_le.mp bot_le

namespace Data
variable {X₁ Y Z : Scheme.{0}} (D : Data K X₁ Y Z) {n : ℕ} (C : CentreChart p K n)

/-- 中心の座標近傍から底空間の座標近傍への射。 -/
def ιU : (D.ZU C).toScheme ⟶ C.U.toScheme := D.ι.resLE C.U (D.ZU C) le_rfl

@[reassoc] theorem ιU_ι : D.ιU C ≫ₘ C.U.ι = (D.ZU C).ι ≫ₘ D.ι := Scheme.Hom.resLE_comp_ι ..

/-- 中心を切り出す座標は中心の上で消える。 -/
theorem centre_vanish {t : Fin C.m} (ht : t ∈ C.S) :
    (D.ιU C).appTop.hom (C.U.topIso.inv.hom (C.c.coord t)) = 0 := by
  have e := appTop_resLE (π := D.ι) (U := C.U) (le_refl (D.ZU C)) (le_refl (D.ZU C)) (C.c.coord t)
  change (D.ιU C).appTop.hom _ = _ at e
  rw [e]
  have m := D.hι ⟨C.U, C.aff⟩ (coord_mem_ideal C.aff K C.hZ t ht)
  rw [Scheme.Hom.ker_apply] at m
  have m' : (D.ι.appLE C.U (D.ZU C) le_rfl).hom (C.c.coord t) = 0 := by
    change (D.ι.appLE C.U (D.ι ⁻¹ᵁ C.U) le_rfl).hom (C.c.coord t) = 0
    rw [← Scheme.Hom.app_eq_appLE]; exact m
  rw [m', map_zero]

/-- 直積の第 j 標準開集合から中心の座標近傍への射。 -/
def βU (j : Fin (n + 1)) : (D.W C j).toScheme ⟶ C.U.toScheme :=
  (D.W C j).ι ≫ₘ pullback.snd _ _ ≫ₘ D.ιU C

/-- 第 j 標準開集合の射影座標の近傍への持ち上げ。 -/
def aj (j : Fin (n + 1)) : (D.W C j).toScheme ⟶ Spec (.of (RingAt k j)) :=
  H4.Work.T04.Hyperplane.lift (pullback.fst (projectiveMap k n) (D.base C)) (le_refl (D.W C j))

@[reassoc] theorem aj_chart (j : Fin (n + 1)) :
    D.aj C j ≫ₘ Segre.chart k j = (D.W C j).ι ≫ₘ pullback.fst _ _ :=
  H4.Work.T04.Hyperplane.lift_chart _ _

/-- 第 j 標準開集合上の比 `T_r / T_j`。 -/
def T (j r : Fin (n + 1)) : Γ((D.W C j).toScheme, ⊤) := Segre.coord (D.aj C j) r

theorem T_self (j : Fin (n + 1)) : D.T C j j = 1 := Segre.coord_self _

open Classical in
/-- 第 j 標準近傍の座標。 -/
def vec (j : Fin (n + 1)) : ULift.{0} (Fin C.m) → Γ((D.W C j).toScheme, ⊤) := fun t =>
  if ht : t.down ∈ C.S then
    (if t.down = C.co j then 0 else D.T C j (C.idx.symm ⟨t.down, ht⟩))
  else (D.βU C j).appTop.hom (C.U.topIso.inv.hom (C.c.coord t.down))

theorem vec_co (j r : Fin (n + 1)) (h : r ≠ j) :
    D.vec C j (ULift.up (C.co r)) = D.T C j r := by
  have hs : C.co r ≠ C.co j := fun e => h (C.co_inj e)
  have hi : C.idx.symm ⟨C.co r, C.co_mem r⟩ = r := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [vec, dif_pos (C.co_mem r), if_neg hs, hi]

theorem vec_self (j : Fin (n + 1)) : D.vec C j (ULift.up (C.co j)) = 0 := by
  simp [vec, C.co_mem j]

theorem vec_out (j : Fin (n + 1)) {t : Fin C.m} (ht : t ∉ C.S) :
    D.vec C j (ULift.up t) = (D.βU C j).appTop.hom (C.U.topIso.inv.hom (C.c.coord t)) := by
  simp only [vec, dif_neg ht]

/-- 第 j 標準近傍の座標への射。 -/
def α (j : Fin (n + 1)) : (D.W C j).toScheme ⟶ affineSpaceOver k C.m :=
  AffineSpace.homOfVector ((D.W C j).ι ≫ₘ pullback.snd _ _ ≫ₘ D.base C) (D.vec C j)

theorem βU_vanish (j : Fin (n + 1)) {t : Fin C.m} (ht : t ∈ C.S) :
    (D.βU C j).appTop.hom (C.U.topIso.inv.hom (C.c.coord t)) = 0 := by
  unfold βU
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  change ((D.W C j).ι ≫ₘ pullback.snd _ _).appTop.hom ((D.ιU C).appTop.hom _) = _
  rw [D.centre_vanish C ht, map_zero]

theorem α_subst (j : Fin (n + 1)) :
    D.α C j ≫ₘ substMap k C.m C.S (C.co j) = D.βU C j ≫ₘ C.c.map := by
  classical
  apply AffineSpace.hom_ext
  · change D.α C j ≫ₘ substMap k C.m C.S (C.co j) ≫ₘ affineSpaceStruct k C.m =
      D.βU C j ≫ₘ C.c.map ≫ₘ affineSpaceStruct k C.m
    rw [substMap_comp_struct, C.c.comp_struct, α, AffineSpace.homOfVector_over]
    unfold βU base
    rw [Category.assoc, Category.assoc, ιU_ι_assoc]
  intro t
  obtain ⟨t⟩ := t
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  change (D.α C j).appTop.hom ((substMap k C.m C.S (C.co j)).appTop.hom _) =
    (D.βU C j).appTop.hom (C.c.map.appTop.hom _)
  rw [substMap_appTop_coord, appTop_chart_coord]
  have hv (u : Fin C.m) : (D.α C j).appTop.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up u)) = D.vec C j (ULift.up u) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  by_cases hi : t ∈ C.S ∧ t ≠ C.co j
  · rw [if_pos hi, map_mul, hv, hv, vec_self, mul_zero, D.βU_vanish C j hi.1]
  · rw [if_neg hi, hv]
    by_cases ht : t ∈ C.S
    · have e : t = C.co j := by
        by_contra h; exact hi ⟨ht, h⟩
      subst e
      rw [vec_self, D.βU_vanish C j ht]
    · rw [vec_out _ _ _ ht]

variable [IsIntegral X₁]

/-- 第 j 標準近傍への射。 -/
def Φd (j : Fin (n + 1)) : (D.W C j).toScheme ⟶ (C.B D.hπ j).domain.toScheme :=
  (C.B_pullback D.hπ j).lift (D.α C j) (D.βU C j) (D.α_subst C j)

@[reassoc] theorem Φd_chart (j : Fin (n + 1)) :
    D.Φd C j ≫ₘ (C.B D.hπ j).chart.map = D.α C j :=
  (C.B_pullback D.hπ j).lift_fst _ _ _

@[reassoc] theorem Φd_res (j : Fin (n + 1)) :
    D.Φd C j ≫ₘ D.π.resLE C.U (C.B D.hπ j).domain (C.B D.hπ j).domain_le = D.βU C j :=
  (C.B_pullback D.hπ j).lift_snd _ _ _

/-- ブローアップへの射。 -/
def Φx (j : Fin (n + 1)) : (D.W C j).toScheme ⟶ X₁ := D.Φd C j ≫ₘ (C.B D.hπ j).domain.ι

theorem Φx_π (j : Fin (n + 1)) :
    D.Φx C j ≫ₘ D.π = (D.W C j).ι ≫ₘ pullback.snd _ _ ≫ₘ (D.ZU C).ι ≫ₘ D.ι := by
  unfold Φx
  rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι D.π (C.B D.hπ j).domain_le, ← Category.assoc,
    Φd_res, βU, Category.assoc, Category.assoc, ιU_ι]

theorem Φx_π' (j : Fin (n + 1)) :
    D.Φx C j ≫ₘ D.π = ((D.W C j).ι ≫ₘ pullback.snd _ _ ≫ₘ (D.ZU C).ι) ≫ₘ D.ι := by
  rw [D.Φx_π C j]; simp only [Category.assoc]

/-- 例外因子への射。 -/
def ΦY (j : Fin (n + 1)) : (D.W C j).toScheme ⟶ Y :=
  (D.lift (D.Φx C j) _ (D.Φx_π' C j)).choose

@[reassoc] theorem ΦY_i (j : Fin (n + 1)) : D.ΦY C j ≫ₘ D.i = D.Φx C j :=
  (D.lift (D.Φx C j) _ (D.Φx_π' C j)).choose_spec

theorem ΦY_mem (j : Fin (n + 1)) (w : (D.W C j).toScheme) : D.ΦY C j w ∈ D.YU C := by
  change D.ι (D.g (D.ΦY C j w)) ∈ C.U
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, D.hg, ← Category.assoc, ΦY_i, Φx_π]
  rw [← D.ιU_ι C]
  simp only [Scheme.Hom.comp_apply]
  exact (D.ιU C _).2

/-- 例外因子の座標近傍の部分への射。 -/
def ΦU (j : Fin (n + 1)) : (D.W C j).toScheme ⟶ (D.YU C).toScheme :=
  IsOpenImmersion.lift (D.YU C).ι (D.ΦY C j) (by
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨_, D.ΦY_mem C j w⟩, rfl⟩)

@[reassoc] theorem ΦU_ι (j : Fin (n + 1)) : D.ΦU C j ≫ₘ (D.YU C).ι = D.ΦY C j :=
  IsOpenImmersion.lift_fac _ _ _

theorem ΦU_sY (j : Fin (n + 1)) : D.ΦU C j ≫ₘ D.sY C = D.Φx C j := by
  unfold sY
  rw [ΦU_ι_assoc, ΦY_i]

end Data
end H4.Stacks433.Exceptional
end
