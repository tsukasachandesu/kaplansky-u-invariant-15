import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# 体拡大を伴うパラメータで普遍切断を制限する

Adapted from OpenAI, openai/math (Apache-2.0, see LICENSE-Apache-2.0).
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/NumericalDimension/GenericMembers.lean#L287-L333

基礎体上の切断の代わりに任意のパラメータ p : T ⟶ 𝔸(n;S) を使う。
T が一般点のスペクトルでも、源の基底変換に与えた方程式のまま滑らかさを得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.Work.Moving
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {n : Type u} {X S T Y : Scheme.{u}} (f : X ⟶ S)
  (p : T ⟶ 𝔸(n;S)) {a : Y ⟶ X} {b : Y ⟶ T}

def parameterOver (a : Y ⟶ X) (b : Y ⟶ T) (p : T ⟶ 𝔸(n;S)) : Y ⟶ 𝔸(n;X) :=
  AffineSpace.homOfVector a (fun i => b.appTop (p.appTop (AffineSpace.coord S i)))

theorem parameter_square {g : T ⟶ S} (sq : IsPullback a b f g)
    (hp : p ≫ 𝔸(n;S) ↘ S = g) :
    IsPullback (parameterOver a b p) b (AffineSpace.map n f) p := by
  have e : parameterOver a b p ≫ AffineSpace.map n f = b ≫ p := by
    apply AffineSpace.hom_ext
    · simp only [Category.assoc,AffineSpace.map_over,hp,parameterOver,
        AffineSpace.homOfVector_over_assoc,sq.w]
    · intro i
      change (parameterOver a b p).appTop ((AffineSpace.map n f).appTop (AffineSpace.coord S i)) =
        b.appTop (p.appTop (AffineSpace.coord S i))
      rw [AffineSpace.map_appTop_coord]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  apply IsPullback.of_right (h₁₂ := 𝔸(n;X) ↘ X) (h₂₂ := 𝔸(n;S) ↘ S)
    (v₁₃ := f) _ e (AffineSpace.isPullback_map f).flip
  simpa only [parameterOver,AffineSpace.homOfVector_over,hp] using sq

theorem smooth_parameter_over {g : T ⟶ S} (sq : IsPullback a b f g)
    (hp : p ≫ 𝔸(n;S) ↘ S = g) (J : 𝔸(n;X).IdealSheafData)
    [Smooth (pullback.snd (J.subschemeι ≫ AffineSpace.map n f) p)] :
    Smooth ((J.comap (parameterOver a b p)).subschemeι ≫ b) := by
  let s := parameterOver a b p
  have h := (IsPullback.of_hasPullback s J.subschemeι).flip.paste_vert
    (parameter_square f p sq hp)
  have h' : Smooth (pullback.fst s J.subschemeι ≫ b) := by
    rw [← h.isoPullback_hom_snd]
    infer_instance
  have hi : (J.comap s).subschemeι = (J.comapIso s).hom ≫ pullback.fst s J.subschemeι := by
    simp
  change Smooth ((J.comap s).subschemeι ≫ b)
  rw [hi,Category.assoc]
  infer_instance

#print axioms parameter_square
#print axioms smooth_parameter_over
end H4.Work.Moving
end
