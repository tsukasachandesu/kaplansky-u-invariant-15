import H4BlowupCoordinates

/-!
# ブローアップから射影空間への射

斉次方程式の比が定める射を貼り合わせ、全ての標準開で比例関係が成り立つことを示す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup
namespace H4.LM.ProjectiveIdeal.Equations
open Segre ProjectiveBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X Y T S : Scheme.{0}} {I : X.IdealSheafData}
  {q : X ⟶ Spec (.of k)} {E : Equations q I}

namespace Local
variable {f : T ⟶ X}

def map (c : E.Local f) : T ⟶ projectiveSpaceOfDim k E.n := c.b ≫ chart k c.l

theorem map_base (c : E.Local f) : c.map ≫ projectiveMap k E.n = f ≫ q := by
  rw [map, Category.assoc, c.base_eq]

def pull (c : E.Local f) (u : S ⟶ T) : E.Local (u ≫ f) where
  i := c.i
  l := c.l
  a := u ≫ c.a
  b := u ≫ c.b
  ha := by rw [Category.assoc, Category.assoc, c.ha]
  base_eq := by rw [Category.assoc, c.base_eq, Category.assoc]
  rel r := by rw [val_comp, val_comp, coord_comp, c.rel, map_mul]

theorem agree_affine [IsAffine T] {g : T ⟶ X} (c : E.Local f) (d : E.Local g)
    (w : f = g) (hI : IsLocallyGeneratedByNonZeroDivisor (I.comap f)) : c.map = d.map := by
  subst g
  have hu := regular hI _ (E.pivot f c.a c.ha c.b c.rel)
  have h := c.ha.symm.trans d.ha
  apply chart_eq c.b d.b (c.base_eq.trans d.base_eq.symm)
  intro r
  apply sub_eq_zero.mp
  apply (mem_nonZeroDivisors_iff.mp hu).1
  rw [mul_sub, ← c.rel, ← mul_assoc, ← c.rel, E.scale _ _ h, E.scale _ _ h d.l,
    d.rel r, mul_assoc, sub_self]

theorem agree {g : T ⟶ X} (c : E.Local f) (d : E.Local g)
    (w : f = g) (hI : IsLocallyGeneratedByNonZeroDivisor (I.comap f)) : c.map = d.map := by
  apply T.affineCover.hom_ext
  intro t
  let u := T.affineCover.f t
  have hi : IsLocallyGeneratedByNonZeroDivisor (I.comap (u ≫ f)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact hI.comap_of_isOpenImmersion _
  have h := (c.pull u).agree_affine (d.pull u) (by rw [w]) hi
  simpa only [map, pull, Category.assoc] using h

theorem rel_general (c : E.Local f) {i : Fin (E.m+1)} (a : T ⟶ Spec (.of (RingAt k i)))
    (ha : f ≫ E.j = a ≫ chart k i) {l : Fin (E.n+1)}
    (b : T ⟶ Spec (.of (RingAt k l))) (hb : c.map = b ≫ chart k l) (r : Fin (E.n+1)) :
    E.val a r = E.val a l * coord b r := by
  have w := ha.symm.trans c.ha
  rw [E.scale _ _ w r, E.scale _ _ w l, c.rel r, c.rel l, transition _ _ hb r,
    mul_assoc, mul_assoc]

end Local

/-- 斉次座標を正規化したすべての組についての方程式。 -/
def Proportional (E : Equations q I) (π : Y ⟶ X) (u : Y ⟶ projectiveSpaceOfDim k E.n) : Prop :=
  ∀ {T : Scheme.{0}} (g : T ⟶ Y) {i : Fin (E.m+1)} (a : T ⟶ Spec (.of (RingAt k i))),
    g ≫ π ≫ E.j = a ≫ chart k i →
    ∀ {l : Fin (E.n+1)} (b : T ⟶ Spec (.of (RingAt k l))), g ≫ u = b ≫ chart k l →
    ∀ r, E.val a r = E.val a l * coord b r

theorem toProjective (E : Equations q I) (π : Y ⟶ X)
    (hI : IsLocallyGeneratedByNonZeroDivisor (I.comap π)) :
    ∃ u : Y ⟶ projectiveSpaceOfDim k E.n, u ≫ projectiveMap k E.n = π ≫ q ∧
      E.Proportional π u := by
  choose S g hg hc h using E.local_exists π hI
  let c (y : Y) := (h y).some
  let 𝒰 : Y.OpenCover := {
    I₀ := Y, X := S, f := g
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun y => ⟨y,hc y⟩, hg⟩ }
  have w (x y : Y) : pullback.fst (g x) (g y) ≫ (c x).map =
      pullback.snd (g x) (g y) ≫ (c y).map := by
    let l := pullback.fst (g x) (g y)
    let r := pullback.snd (g x) (g y)
    have h' : IsLocallyGeneratedByNonZeroDivisor (I.comap (l ≫ g x ≫ π)) := by
      rw [← Category.assoc, Scheme.IdealSheafData.comap_comp]
      exact hI.comap_of_isOpenImmersion _
    have eq := ((c x).pull l).agree ((c y).pull r) (pullback.condition_assoc π) h'
    simpa only [Local.map, Local.pull, Category.assoc] using eq
  let u := 𝒰.glueMorphisms (fun y => (c y).map) w
  have hu (y : Y) : g y ≫ u = (c y).map := 𝒰.ι_glueMorphisms _ _ y
  refine ⟨u, ?_, ?_⟩
  · apply 𝒰.hom_ext
    intro y
    change g y ≫ u ≫ _ = g y ≫ π ≫ q
    rw [← Category.assoc, hu, Local.map_base, Category.assoc]
  · intro T f i a ha l b hb r
    apply Scheme.OpenCover.ext_elem _ _ (𝒰.pullback₁ f)
    intro y
    let p := pullback.fst f (g y)
    let t := pullback.snd f (g y)
    have hw : t ≫ g y = p ≫ f := pullback.condition.symm
    have h₁ : (t ≫ g y ≫ π) ≫ E.j = (p ≫ a) ≫ chart k i := by
      rw [← Category.assoc t, hw, Category.assoc, Category.assoc, Category.assoc, ha]
    have h₂ : ((c y).pull t).map = (p ≫ b) ≫ chart k l := by
      change (t ≫ (c y).b) ≫ _ = _
      rw [Category.assoc]
      change t ≫ (c y).map = _
      rw [← hu, ← Category.assoc, hw, Category.assoc, hb, Category.assoc]
    change p.appTop (E.val a r) = p.appTop (E.val a l * coord b r)
    rw [map_mul, ← val_comp, ← val_comp, ← coord_comp]
    exact ((c y).pull t).rel_general _ h₁ _ h₂ r

#print axioms toProjective
end H4.LM.ProjectiveIdeal.Equations
end
