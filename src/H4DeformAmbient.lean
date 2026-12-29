import H4Work03ProperLine
import H4A4Geometry

/-!
# ブローアップ 1 回の変形　土台 V × ℙ¹ とファイバー

`Relative.Deform` の変形空間 M = Bl_{Z×0}(V × ℙ¹) の土台を作る。
V × ℙ¹ を同じ基底上の `Source` にし、有理点上のファイバー V × {0} を
余次元 1 の `Component` にする。成分の源は V 自身なので、後で
`Same p ⟨V,ls⟩ ⟨a.c.D,…⟩` を恒等同型で与えられる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.LM
namespace H4.LM.Corrected.Pencil.Deformation
open H4.Work.FlagProbe.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} (V : Source p)

/-- 変形の土台 V × ℙ¹。 -/
abbrev total : Scheme.{0} := pullback (V.f ≫ₘ p) (projectiveMap k 1)
/-- V への射影。 -/
abbrev down : total V ⟶ V.Y := pullback.fst (V.f ≫ₘ p) (projectiveMap k 1)
/-- ℙ¹ への射影。変形の助変数。 -/
abbrev param : total V ⟶ projectiveSpace k 1 := pullback.snd (V.f ≫ₘ p) (projectiveMap k 1)

instance total_integral : IsIntegral (total V) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (V.f ≫ₘ p)
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (down V)

instance down_smooth : Smooth (down V) := by
  have := H4.Stacks433.Cotangent.smooth_projective k 1
  exact MorphismProperty.pullback_fst (P := @Smooth) _ _ this

instance down_proper : IsProper (down V) := by
  have := projectiveMap_proper k 1
  exact MorphismProperty.pullback_fst (P := @IsProper) _ _ this

/-- V × ℙ¹ を同じ基底上の源にする。 -/
def ambient : Source p where
  Y := total V
  f := down V ≫ₘ V.f
  smooth := by rw [Category.assoc]; infer_instance
  proper := inferInstance
  compact := by rw [Category.assoc]; infer_instance
  qp := by
    rw [Category.assoc]
    exact quasiProjective_product (V.f ≫ₘ p) (projectiveMap k 1) V.qp (qp k 1)

theorem ambient_dim : (ambient V).dim = V.dim + 1 := by
  have h := H4.Work.T03.line_height (V.f ≫ₘ p)
  change (Order.height (genericPoint (total V))).toNat = (Order.height (genericPoint V.Y)).toNat + 1
  rw [h, ENat.toNat_add V.finiteDim (by simp), ENat.toNat_one]

/-- ℙ⁰ の唯一の有理点。 -/
def pointZero : Spec (.of k) ⟶ projectiveSpace k 0 := (zero_iso k).choose

theorem pointZero_base : pointZero (k := k) ≫ₘ projectiveMap k 0 = 𝟙 _ :=
  (zero_iso k).choose_spec.1

theorem pointZero_back : projectiveMap k 0 ≫ₘ pointZero (k := k) = 𝟙 _ :=
  (zero_iso k).choose_spec.2

/-- ℙ¹ の零点。座標超平面 X₁ = 0 を通して定める。 -/
def zeroPoint : Spec (.of k) ⟶ projectiveSpace k 1 := pointZero ≫ₘ incl k 0

theorem zeroPoint_base : zeroPoint (k := k) ≫ₘ projectiveMap k 1 = 𝟙 _ := by
  rw [zeroPoint, Category.assoc, over_base, pointZero_base]

/-- 超平面を通る射は零点を通る。 -/
theorem through_zero {T : Scheme.{0}} (b : T ⟶ projectiveSpace k 0) :
    b ≫ₘ incl k 0 = (b ≫ₘ projectiveMap k 0) ≫ₘ zeroPoint := by
  rw [zeroPoint, ← Category.assoc, Category.assoc b, pointZero_back, Category.comp_id]

theorem range_incl (y : projectiveSpace k 1) :
    y ∈ Set.range (incl k 0) ↔ ∃ t, zeroPoint t = y := by
  constructor
  · rintro ⟨w, rfl⟩
    have e : pointZero (projectiveMap k 0 w) = w := by
      rw [← Scheme.Hom.comp_apply, pointZero_back]; rfl
    exact ⟨projectiveMap k 0 w, by rw [zeroPoint, Scheme.Hom.comp_apply, e]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨pointZero t, rfl⟩

/-- ファイバー V × {0} への閉埋め込み。 -/
def zeroSection : V.Y ⟶ total V :=
  rowSection k (V.f ≫ₘ p) (projectiveMap k 1) zeroPoint zeroPoint_base

instance zeroSection_closed : IsClosedImmersion (zeroSection V) := by
  have := projectiveMap_proper k 1
  unfold zeroSection
  infer_instance

theorem zeroSection_down : zeroSection V ≫ₘ down V = 𝟙 _ := row_fst ..

theorem zeroSection_param : zeroSection V ≫ₘ param V = (V.f ≫ₘ p) ≫ₘ zeroPoint := row_snd ..

/-- 変形空間の特殊ファイバーの台。源は V 自身。 -/
def zeroFibre : Component p (ambient V) where
  D := V
  i := zeroSection V
  closed := inferInstance
  overBase := by
    change zeroSection V ≫ₘ (down V ≫ₘ V.f) = V.f
    rw [← Category.assoc, zeroSection_down, Category.id_comp]
  codim := (ambient_dim V).symm

/-- ファイバーの台は助変数で超平面に入る点全体。 -/
theorem range_zeroSection (z : total V) :
    z ∈ Set.range (zeroSection V) ↔ param V z ∈ Set.range (incl k 0) := by
  rw [range_incl]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(V.f ≫ₘ p) y, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, zeroSection_param]⟩
  · rintro ⟨t, ht⟩
    have sq := row_square k (V.f ≫ₘ p) (projectiveMap k 1) zeroPoint zeroPoint_base
    have m : z ∈ Set.range (pullback.fst (param V) zeroPoint) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨t, ht⟩
    obtain ⟨w, hw⟩ := m
    refine ⟨sq.isoPullback.inv w, ?_⟩
    have e : sq.isoPullback.inv ≫ₘ zeroSection V = pullback.fst (param V) zeroPoint :=
      sq.isoPullback_inv_fst
    rw [← Scheme.Hom.comp_apply, e]
    exact hw

section prime
open H4.Work.T04.Hyperplane

open Classical in
/-- 各点で使う ℙ¹ の座標開集合。零点の上では X₀ ≠ 0。 -/
def ix (x : total V) : Fin 2 := if x ∈ patch (param V) 0 then 0 else 1

theorem mem_ix (x : total V) : x ∈ patch (param V) (ix V x) := by
  unfold ix
  split_ifs with h
  · exact h
  · obtain ⟨j, hj⟩ := exists_chart (param V) x
    have e : j = 1 := by
      fin_cases j
      · exact absurd hj h
      · rfl
    rwa [e] at hj

theorem zero_not_last (t : V.Y) : zeroSection V t ∉ patch (param V) 1 := by
  intro h
  have e : param V (zeroSection V t) = incl k 0 (pointZero ((V.f ≫ₘ p) t)) := by
    rw [← Scheme.Hom.comp_apply, zeroSection_param, Scheme.Hom.comp_apply, zeroPoint,
      Scheme.Hom.comp_apply]
  have h' : incl k 0 (pointZero ((V.f ≫ₘ p) t)) ∈ (Segre.chart k (Fin.last (0+1))).opensRange := by
    rw [← e]; exact h
  exact avoid_last k 0 _ h'

/-- アフィン開集合上でファイバーの定義イデアルは X₁/X₀ で生成される。 -/
theorem fibre_ideal {U : (total V).Opens} (hU : IsAffineOpen U) (h : U ≤ patch (param V) 0) :
    (zeroSection V).ker.ideal ⟨U, hU⟩ = Ideal.span {coeff (param V) h 1} := by
  let g := zeroSection V
  let c := lift (param V) h
  apply local_ideal g U hU (Segre.coord c 1)
  · change (g ∣_ U).appTop (Segre.coord c 1) = 0
    rw [← Segre.coord_comp]
    apply vanishes k (0 : I 1) _ ((g ⁻¹ᵁ U).ι ≫ₘ (V.f ≫ₘ p) ≫ₘ pointZero)
    rw [Category.assoc, lift_chart, ← Category.assoc, morphismRestrict_ι, Category.assoc,
      zeroSection_param, zeroPoint]
    simp only [Category.assoc]
  · intro T a e
    have ez : Segre.coord (a ≫ₘ c) 1 = 0 := (Segre.coord_comp ..).trans e
    let β := dropLast k (0 : I 0) (a ≫ₘ c) ≫ₘ Segre.chart k (0 : I 0)
    have eq1 : a ≫ₘ U.ι ≫ₘ param V = β ≫ₘ incl k 0 := by
      rw [← lift_chart (param V) h, ← Category.assoc]
      change (a ≫ₘ c) ≫ₘ Segre.chart k (0 : I 0).castSucc = _
      rw [← back k (0 : I 0) (a ≫ₘ c) ez, Category.assoc, ← chart_incl]
      simp only [β, Category.assoc]
    have eq2 : (a ≫ₘ U.ι) ≫ₘ param V = (a ≫ₘ U.ι ≫ₘ down V ≫ₘ V.f ≫ₘ p) ≫ₘ zeroPoint := by
      rw [Category.assoc, eq1, through_zero]
      congr 1
      rw [← over_base k 0, ← Category.assoc, ← eq1]
      simp only [Category.assoc]
      rw [← pullback.condition]
    have sq := row_square k (V.f ≫ₘ p) (projectiveMap k 1) zeroPoint zeroPoint_base
    let ℓ : T ⟶ V.Y := sq.lift (a ≫ₘ U.ι) (a ≫ₘ U.ι ≫ₘ down V ≫ₘ V.f ≫ₘ p) eq2
    have hℓ : a ≫ₘ U.ι = ℓ ≫ₘ g := (sq.lift_fst ..).symm
    let H := isPullback_morphismRestrict g U
    have he := H.lift_fst a ℓ hℓ
    exact ⟨_, he, fun d hd => (cancel_mono (g ∣_ U)).mp (hd.trans he.symm)⟩

theorem stalk_ideal (j : Fin 2) (t : V.Y) (ht : zeroSection V t ∈ patch (param V) j) :
    RingHom.ker ((zeroSection V).stalkMap t).hom =
      Ideal.span {(total V).presheaf.germ (patch (param V) j) _ ht
        (coeff (param V) (le_refl _) 1)} := by
  fin_cases j
  swap
  · exact (zero_not_last V t ht).elim
  obtain ⟨U, hU, hy, h⟩ := exists_isAffineOpen_mem_and_subset ht
  have hU' : U ≤ patch (param V) 0 := h
  rw [H4.LM.IAS.ker_germ (zeroSection V) t ⟨U, hU⟩ hy, fibre_ideal V hU hU', Ideal.map_span,
    Set.image_singleton]
  exact congrArg (fun r => Ideal.span {r}) (at_point (param V) hy le_rfl hU' 1)

/-- 特殊ファイバー V × {0} は局所方程式 X₁/X₀ をもつ素因子。 -/
def zeroPrime : LogModel.Prime (ambient V) where
  c := zeroFibre V
  chart x := patch (param V) (ix V x)
  mem x := mem_ix V x
  eqn x := coeff (param V) (le_refl _) 1
  outside x z hz hn := by
    rw [← Scheme.mem_basicOpen, basic]
    refine ⟨hz, ?_⟩
    by_contra hl
    apply hn
    change z ∈ Set.range (zeroSection V)
    rw [range_zeroSection]
    exact outside k (param V z) hl
  inside x t ht := stalk_ideal V (ix V x) t ht

end prime

#check @ambient
#check @zeroFibre
#print axioms ambient_dim
#print axioms zeroFibre
#print axioms range_zeroSection
#print axioms zeroPrime
end H4.LM.Corrected.Pencil.Deformation
end
