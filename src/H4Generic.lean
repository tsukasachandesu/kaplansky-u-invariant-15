import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Stalk

/-!
# §7.1、命題 9 C — 一般点への制限

Y が旗多様体、f : Y ⟶ X が最初の直線を取る射、K = F(Y) の場合を想定する。
整スキームの支配射から関数体の埋め込みを構成し、V とのファイバー積で
一般点への制限が可換になることを示す。旗多様体についての整性と支配性は仮定。
係数変換と Chow 群の制限についての仮定は Lift.ofChow に明記した。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

namespace H4.Generic

universe u v

section Lift

/-- §7.1 の持ち上げに必要な加法群と v 倍写像の性質。
S と T はそれぞれ積と一般ファイバーの全コホモロジー群。 -/
structure Lift (S T : Type*) [AddCommGroup S] [AddCommGroup T] (f : S →+ T) where
  vS : S →+ S
  vT : T →+ T
  comm : ∀ x, f (vS x) = vT (f x)
  nil : ∀ y, vT (vT (vT y)) = 0
  modV : ∀ y, ∃ x t, y = f x + vT t

variable {S T : Type*} [AddCommGroup S] [AddCommGroup T] {f : S →+ T}

/-- Chow 群への特殊化と制限が可換であり、Chow 類の閉包による持ち上げと
積上の特殊化が全射で、一般ファイバー上の特殊化の核が v の像ならばよい。 -/
def Lift.ofChow {C D : Type*} [AddCommGroup C] [AddCommGroup D]
    (vS : S →+ S) (vT : T →+ T)
    (comm : ∀ x, f (vS x) = vT (f x)) (nil : ∀ y, vT (vT (vT y)) = 0)
    (redS : S →+ C) (redT : T →+ D) (res : C →+ D)
    (square : ∀ x, redT (f x) = res (redS x))
    (liftS : Function.Surjective redS) (closure : Function.Surjective res)
    (ker : ∀ y, redT y = 0 → ∃ t, y = vT t) : Lift S T f where
  vS := vS
  vT := vT
  comm := comm
  nil := nil
  modV y := by
    obtain ⟨c, hc⟩ := closure (redT y)
    obtain ⟨x, hx⟩ := liftS c
    obtain ⟨t, ht⟩ := ker (y - f x) (by rw [map_sub, square, hx, hc, sub_self])
    exact ⟨x, t, by rw [← ht, add_sub_cancel]⟩

/-- v の係数を順に三度持ち上げる。v による約分や係数の一意性は不要。 -/
theorem Lift.surj (d : Lift S T f) : Function.Surjective f := by
  intro y
  obtain ⟨x₀, y₁, h₀⟩ := d.modV y
  obtain ⟨x₁, y₂, h₁⟩ := d.modV y₁
  obtain ⟨x₂, y₃, h₂⟩ := d.modV y₂
  refine ⟨x₀ + d.vS (x₁ + d.vS x₂), ?_⟩
  rw [h₀, h₁, h₂]
  simp only [map_add, d.comm, d.nil, add_zero]

end Lift

variable {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
variable (f : Y ⟶ X) [IsDominant f]

/-- 支配射は一般点を一般点に写す。 -/
theorem generic_image : f (genericPoint Y) = genericPoint X := by
  have h := (genericPoint_spec Y).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec X)

/-- 一般点の茎の間の準同型 F(X) → K。 -/
def fieldMap : X.functionField ⟶ Y.functionField :=
  X.presheaf.stalkSpecializes (specializes_of_eq (generic_image f)) ≫
    f.stalkMap (genericPoint Y)

theorem fieldMap_injective : Function.Injective (fieldMap f).hom :=
  (fieldMap f).hom.injective

/-- 任意の空でない開集合上の切断について、この埋め込みは引き戻しと両立する。 -/
theorem germ_compat (U : X.Opens) [Nonempty U] :
    X.germToFunctionField U ≫ fieldMap f =
      f.app U ≫ Y.presheaf.germ (f ⁻¹ᵁ U) (genericPoint Y)
        (show f (genericPoint Y) ∈ U by
          rw [generic_image f]
          exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
            (by simpa using ‹Nonempty U›)) := by
  unfold Scheme.germToFunctionField fieldMap
  rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]

/-- 一般点をスキームの射として扱う。 -/
abbrev eta (T : Scheme.{u}) [IsIntegral T] : Spec T.functionField ⟶ T :=
  T.fromSpecStalk (genericPoint T)

/-- 旗の与える K 値点。 -/
abbrev point : Spec Y.functionField ⟶ X := eta Y ≫ f

/-- x : Spec K ⟶ X は Spec F(X) を経由する。 -/
theorem point_factor : Spec.map (fieldMap f) ≫ eta X = point f := by
  unfold fieldMap point eta
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

variable {S V : Scheme.{u}} (s : X ⟶ S) (v₀ : V ⟶ S)

/-- a × id_V の射。 -/
def slice {T : Scheme.{u}} (a : T ⟶ X) : pullback (a ≫ s) v₀ ⟶ pullback s v₀ :=
  pullback.map _ _ _ _ a (𝟙 V) (𝟙 S) (by simp) (by simp)

/-- V_K ⟶ V_{F(X)} をスキームの射として構成する。 -/
def changeField :
    pullback (point f ≫ s) v₀ ⟶ pullback (eta X ≫ s) v₀ :=
  pullback.map _ _ _ _ (Spec.map (fieldMap f)) (𝟙 V) (𝟙 S)
    (by rw [Category.comp_id, ← Category.assoc, point_factor]) (by simp)

/-- V_K ⟶ V_{F(X)} ⟶ X ×_S V の合成は x × id_V。 -/
theorem slice_factor :
    changeField f s v₀ ≫ slice s v₀ (eta X) = slice s v₀ (point f) := by
  unfold changeField slice
  rw [pullback.map_comp]
  simp only [point_factor, Category.id_comp]

variable (A : Scheme.{u}ᵒᵖ ⥤ Type v)

/-- 上の三角形に反変関手を適用すると α|_{x×V} = γ_K を得る。
特定の理論への適用に必要なのは、この三角形における引き戻しの関手性。 -/
theorem restrict_at_point (α : A.obj (op (pullback s v₀)))
    (γ : A.obj (op (pullback (eta X ≫ s) v₀)))
    (hγ : A.map (slice s v₀ (eta X)).op α = γ) :
    A.map (slice s v₀ (point f)).op α = A.map (changeField f s v₀).op γ := by
  rw [← hγ, ← Functor.map_comp_apply, ← op_comp, slice_factor]

/-- 空でない開集合 U への一般点の持ち上げ。 -/
def etaOpen (U : X.Opens) [h : Nonempty U] : Spec X.functionField ⟶ U :=
  U.fromSpecStalkOfMem (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h))

/-- 一般ファイバーの開集合への射 V_{F(X)} ⟶ U ×_S V。 -/
def genericToOpen (U : X.Opens) [Nonempty U] :
    pullback (eta X ≫ s) v₀ ⟶ pullback (U.ι ≫ s) v₀ :=
  pullback.map _ _ _ _ (etaOpen U) (𝟙 V) (𝟙 S) (by simp [etaOpen, eta]) (by simp)

theorem slice_open (U : X.Opens) [Nonempty U] :
    genericToOpen s v₀ U ≫ slice s v₀ U.ι = slice s v₀ (eta X) := by
  unfold genericToOpen slice
  rw [pullback.map_comp]
  simp only [etaOpen, eta, Scheme.Opens.fromSpecStalkOfMem_ι, Category.id_comp]

/-- γ の開集合上の代表 β と、そこへの制限の全射性から、α を取り、
一般点への制限と K 値点への制限を同時に求める。 -/
theorem spread_and_restrict (U : X.Opens) [Nonempty U]
    (γ : A.obj (op (pullback (eta X ≫ s) v₀)))
    (rep : ∃ β, A.map (genericToOpen s v₀ U).op β = γ)
    (loc : Function.Surjective (A.map (slice s v₀ U.ι).op)) :
    ∃ α, A.map (slice s v₀ (eta X)).op α = γ ∧
      A.map (slice s v₀ (point f)).op α = A.map (changeField f s v₀).op γ := by
  obtain ⟨β, hβ⟩ := rep
  obtain ⟨α, hα⟩ := loc β
  have hγ : A.map (slice s v₀ (eta X)).op α = γ := by
    rw [← slice_open s v₀ U, op_comp, Functor.map_comp_apply, hα, hβ]
  exact ⟨α, hγ, restrict_at_point f s v₀ A α γ hγ⟩

end H4.Generic

end
