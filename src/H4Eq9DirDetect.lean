import H4Work17EndpointModel
import H4EulerSpreadDifferential
import Mathlib.Algebra.DualNumber

/-! # 式 (9)　Grassmann 座標の微分が零なら模型上の接方向は零

担当：Claude（`H4Eq9Split.md`）。監査書 §3.4。

模型の点の茎から体 `K` への写像 `α` と、それに沿う `F` 導分 `δ` を双対数への二つの写像と見る。
Grassmann 座標で `δ` が消えれば二射は一致し、`T17.classify` の一意性で模型上でも一致する。
剰余体値の点だけを比べるのではなく、双対数値の点を使う。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.IncidenceChart H4.LM H4.Work.T17
open H4.Work.T10.Family H4.Work.T05.Plucker Kap15
open H4.Stacks433.EulerGeometry
open Hironaka
namespace H4.Stacks433.Eq9Dir
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- Leibniz 則をもつ `δ` は双対数への環準同型を与える。 -/
def dualMap {R K : Type} [CommRing R] [CommRing K] {α : R →+* K} {δ : R → K}
    (rule : Spread.Rule α δ) : R →+* DualNumber K where
  toFun x := (α x, δ x)
  map_one' := TrivSqZeroExt.ext (map_one _) (by
    have h := rule.mul 1 1
    simp only [one_mul, map_one] at h
    exact add_left_cancel (show δ 1 + δ 1 = δ 1 + 0 by rw [add_zero]; exact h.symm))
  map_mul' x y := TrivSqZeroExt.ext (map_mul _ x y)
    ((rule.mul x y).trans (congrArg (_ + ·) (mul_comm _ _)))
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by
    have h := rule.mul 0 0
    simpa using h)
  map_add' x y := TrivSqZeroExt.ext (map_add _ x y) (rule.add x y)

/-- 点の茎から構造射をたどった射は、基礎体の構造写像そのもの。 -/
theorem fromSpecStalk_structure {F : Type} [Field F] {X : Scheme.{0}} (p : X ⟶ Spec (.of F))
    (x : X) : CategoryStruct.comp (X.fromSpecStalk x) p =
      Spec.map (CommRingCat.ofHom (stalkAlgebraMap F p x)) := by
  have h : p = CategoryStruct.comp X.toSpecΓ
      (Spec.map (CategoryStruct.comp (Scheme.ΓSpecIso (.of F)).inv p.appTop)) := by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  conv_lhs => rw [h]
  rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
  congr 1
  ext c
  simp [stalkAlgebraMap, sectionsAlgebraMap, Scheme.Hom.appLE]

/-- 開の上の全体切断の引き戻しを茎の環の元として読む。 -/
theorem stalk_section {X : Scheme.{0}} (U : X.Opens) (x : X) (hx : x ∈ U) (s : Γ((U : Scheme), ⊤)) :
    (U.fromSpecStalkOfMem x hx).appTop s =
      (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv (X.presheaf.germ U x hx (U.topIso.hom s)) := by
  have e : s = U.toSpecΓ.appTop ((Scheme.ΓSpecIso Γ(X, U)).inv (U.topIso.hom s)) := by
    rw [Scheme.Opens.toSpecΓ_appTop, CommRingCat.comp_apply, Iso.inv_hom_id_apply,
      Iso.hom_inv_id_apply]
  conv_lhs => rw [e]
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,
    ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

variable {F : Type} [Field F] (f : K₀ →+* F)

/-- 監査書 §3.4。Grassmann チャートの座標の微分が全て零なら `δ = 0`。 -/
theorem flat_of_coords {x : model f} {K : Type} [Field K] {α : LocalRing x →+* K}
    {δ : LocalRing x → K} (rule : Spread.Rule α δ)
    (base : ∀ c : F, δ (stalkAlgebraMap F (proj f) x c) = 0)
    (U : (model f).Opens) (hx : x ∈ U) (e : Gr.Index) (y : (U : Scheme) ⟶ Gr.chart)
    (h : CategoryStruct.comp U.ι (toGrass f) = CategoryStruct.comp y (Gr.ι e))
    (coord : ∀ i j, δ ((model f).presheaf.germ U x hx
      (U.topIso.hom (y.appTop (Gr.coords i j)))) = 0) :
    ∀ a, δ a = 0 := by
  intro a
  let φ : LocalRing x →+* DualNumber K := dualMap rule
  let ψ : LocalRing x →+* DualNumber K := (TrivSqZeroExt.inlHom K K).comp α
  let z := CategoryStruct.comp (U.fromSpecStalkOfMem x hx) y
  have chart : CategoryStruct.comp (Spec.map (CommRingCat.ofHom ψ)) z =
      CategoryStruct.comp (Spec.map (CommRingCat.ofHom φ)) z := by
    apply AffineSpace.hom_ext
    · apply H4.LM.Segre.read_mono
      exact Subsingleton.elim _ _
    · rintro ⟨i, j⟩
      have r : z.appTop (Gr.coords i j) = (Scheme.ΓSpecIso (LocalRing x)).inv
          ((model f).presheaf.germ U x hx (U.topIso.hom (y.appTop (Gr.coords i j)))) := by
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        exact stalk_section U x hx _
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        CommRingCat.comp_apply]
      change (Spec.map (CommRingCat.ofHom ψ)).appTop (z.appTop (Gr.coords i j)) =
        (Spec.map (CommRingCat.ofHom φ)).appTop (z.appTop (Gr.coords i j))
      have hc := coord i j
      rw [r]
      generalize (model f).presheaf.germ U x hx (U.topIso.hom (y.appTop (Gr.coords i j))) = t at hc ⊢
      have nat {R S : CommRingCat.{0}} (g : R ⟶ S) (r : R) :
          (Spec.map g).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (g r) :=
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality g) r).symm
      refine (nat (CommRingCat.ofHom ψ) t).trans (Eq.trans ?_ (nat (CommRingCat.ofHom φ) t).symm)
      exact congrArg _ (TrivSqZeroExt.ext rfl hc.symm)
  have proj_eq : CategoryStruct.comp
      (CategoryStruct.comp (Spec.map (CommRingCat.ofHom φ)) ((model f).fromSpecStalk x)) (proj f) =
      CategoryStruct.comp
      (CategoryStruct.comp (Spec.map (CommRingCat.ofHom ψ)) ((model f).fromSpecStalk x)) (proj f) := by
    rw [Category.assoc, Category.assoc, fromSpecStalk_structure, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact TrivSqZeroExt.ext rfl (base c)
  have grass (χ : LocalRing x →+* DualNumber K) :
      CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom χ))
        ((model f).fromSpecStalk x)) (toGrass f) =
      CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom χ)) z) (Gr.ι e) := by
    unfold z
    rw [← U.fromSpecStalkOfMem_ι x hx]
    simp only [Category.assoc, h]
  have both : CategoryStruct.comp (Spec.map (CommRingCat.ofHom ψ)) ((model f).fromSpecStalk x) =
      CategoryStruct.comp (Spec.map (CommRingCat.ofHom φ)) ((model f).fromSpecStalk x) := by
    let w := CategoryStruct.comp (Spec.map (CommRingCat.ofHom ψ)) ((model f).fromSpecStalk x)
    have ho := (classify f _ (CategoryStruct.comp w (proj f)) (CategoryStruct.comp w (toGrass f))).mp
      (by
        rw [diag_model, Category.assoc, ← projection_over]
        rw [toGrass, ← Category.assoc, ← Category.assoc]
        exact @H4.Work.T17.universal _ (CategoryStruct.comp w (groundProjection f)))
    refine ho.unique ⟨rfl, rfl⟩ ⟨proj_eq, ?_⟩
    change CategoryStruct.comp _ (toGrass f) = CategoryStruct.comp w (toGrass f)
    unfold w
    rw [grass, grass, chart]
  have m : Spec.map (CommRingCat.ofHom ψ) = Spec.map (CommRingCat.ofHom φ) :=
    (cancel_mono ((model f).fromSpecStalk x)).mp both
  have q := congrArg (fun g : CommRingCat.of (LocalRing x) ⟶ CommRingCat.of (DualNumber K) =>
    (g.hom a).snd) (Spec.map_injective m)
  exact q.symm

#print axioms dualMap
#print axioms fromSpecStalk_structure
#print axioms flat_of_coords
end H4.Stacks433.Eq9Dir
end
