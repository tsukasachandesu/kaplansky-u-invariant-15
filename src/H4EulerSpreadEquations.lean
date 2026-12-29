import H4EulerSpreadRelative

/-!
# 射影化した相対方向を切り出す大域切断

任意の試験射で引き戻した切断の値を検査する。非被約スキームも許す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Work.T06 Hironaka H4.Stacks433.Cotangent H4.Stacks433.Cotangent.ClosedLift
variable {ι : Type} {φ : k →+* K} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of K)}
    {d : Y ⟶ X} [IsPreimmersion d] [Flat d]
    {s : P ⟶ Spec (.of k)} {t : V ⟶ Spec (.of K)} {i : P ⟶ X} {e : V ⟶ Y} {j : V ⟶ P}
open scoped Classical
variable {A : Projectivization p s i} {B : Projectivization q t e} (C : Image A B d j)
variable (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))
    (b : Parameters k φ ι)

theorem test_pull {Z : Scheme.{0}} {v : T ⟶ X} {w : Z ⟶ X} {L : Line T}
    (a : Direction p v L) (u : Z ⟶ T) (e : u ≫ₘ v = w) :
    ∃ a' : Direction p w (L.pull u), ∀ z l, (Raw.ofDirection a').value l z =
      u.stalkMap z ((Raw.ofDirection a).value l (u z)) := by
  subst w
  obtain ⟨a',sc,ev⟩ := pull_direction a u rfl
  refine ⟨a',fun z => ?_⟩
  rintro (_|⟨U,c⟩)
  · exact sc z
  by_cases hy : v (u z) ∈ U
  · rw [Raw.eval _ c z hy,Raw.eval _ c (u z) hy]
    exact ev _ _ _ _ _
  have h' : (u ≫ₘ v) z ∉ U := hy
  simp only [Raw.value,dif_neg h',dif_neg hy,map_zero]

include base b in
theorem Image.defining (f : T ⟶ V) (r : T ⟶ A.space.Y) (hr : r ≫ₘ A.space.f = f ≫ₘ j) :
    ∃ σ : ι → Bertini.Values T, (∀ i, (A.hyperplane.pull r).IsSection (σ i)) ∧
      ∀ {Z : Scheme.{0}} (u : Z ⟶ T),
        (∃ v : Z ⟶ B.space.Y, v ≫ₘ B.space.f = u ≫ₘ f ∧ v ≫ₘ C.r = u ≫ₘ r) ↔
          ∀ i z, (u.stalkMap z).hom (σ i (u z)) = 0 := by
  have eq : r ≫ₘ A.space.f ≫ₘ i = (f ≫ₘ e) ≫ₘ d := by
    rw [← Category.assoc,hr,Category.assoc,Category.assoc,C.comm]
  obtain ⟨a,ha⟩ := test_pull A.quotient r eq
  refine ⟨fun i z => onField d q (a.d z) (b.val i),fun i => regular_field d q a _,?_⟩
  intro Z u
  have e' : u ≫ₘ (f ≫ₘ e) ≫ₘ d = ((u ≫ₘ f) ≫ₘ e) ≫ₘ d := by simp only [Category.assoc]
  obtain ⟨a',ha'⟩ := test_pull a u e'
  have fits : Fits a' A.quotient (u ≫ₘ r) := by
    apply Raw.fits
    intro z
    refine ⟨1,fun l => ?_⟩
    rw [Units.val_one,one_mul,ha',ha,Scheme.Hom.stalkMap_comp]
    rfl
  have values (z : Z) (c : K) : onField d q (a'.d z) c =
      (u.stalkMap z).hom (onField d q (a.d (u z)) c) := by
    obtain ⟨l,h,-⟩ := field_test (p:=p) d q ((f ≫ₘ e) (u z)) c
    rw [← h a' z rfl,← h a (u z) rfl,ha']
  constructor
  · rintro ⟨v,hv,he⟩ l z
    rw [← he] at fits
    exact (values z _).symm.trans (C.field_zero _ a' v hv fits z _)
  · intro van
    exact C.factor base b _ a' (fun z l => (values z _).trans (van l z))
      (u ≫ₘ r) (by rw [Category.assoc,hr,Category.assoc]) fits

#print axioms Image.defining

end H4.Stacks433.EulerGeometry.Spread
end
