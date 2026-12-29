import H4Eq10Rows

/-! # 同じ K 上の指定点と全逆像の普遍性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.LM H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
variable {E : Type} [Field E]
variable {K : Type} [Field K]

/-- 指定点への一致を、全ての試験射について斉次座標で述べたもの。 -/
def PointFiber (p : X ⟶ Spec (.of K)) (c : Family X 15)
    (v : Fin 16 → K) (i : Y ⟶ X) : Prop :=
  ∀ ⦃T : Scheme.{0}⦄ (r : T ⟶ X), (∃ h : T ⟶ Y, h ≫ₘ i = r) ↔
    Same (Homogeneous.read r c) (constant (r ≫ₘ p) v)

theorem projective_equal (g : E →+* K) (b : Spec (.of E) ⟶ projectiveSpace k 15)
    (v : Fin 16 → E) (hv : Same (std b) (constant (𝟙 _) v))
    (p : X ⟶ Spec (.of K)) (c : X ⟶ projectiveSpace k 15)
    (h : c ≫ₘ projectiveMap k 15 = (p ≫ₘ Spec.map (CommRingCat.ofHom g) ≫ₘ b) ≫ₘ
      projectiveMap k 15) :
    c = p ≫ₘ Spec.map (CommRingCat.ofHom g) ≫ₘ b ↔
    Same (std c) (constant p (fun i => g (v i))) := by
  have he := hv.base (p ≫ₘ Spec.map (CommRingCat.ofHom g))
  rw [std_read,constant_read,Category.comp_id,Category.assoc] at he
  have ec : constant (p ≫ₘ Spec.map (CommRingCat.ofHom g)) v =
      constant p (fun i => g (v i)) := by
    funext i x
    exact κ_spec p g x _
  rw [ec] at he
  exact ⟨fun e => e.symm ▸ he,fun hs => Homogeneous.hom_ext h (hs.trans he.symm)⟩

theorem fiber_equation {T V U : Scheme.{0}} {j : V ⟶ X} {q : V ⟶ U}
    {i : T ⟶ V} {a : T ⟶ X} {p : T ⟶ U} {r : X ⟶ Y} {x : U ⟶ Y}
    {s : X ⟶ Z} {t : U ⟶ Z}
    (hy : IsPullback j q s t) (hp : IsPullback a p r x) (ei : i ≫ₘ j = a)
    (ep : i ≫ₘ q = p) :
    Mono i ∧ ∀ ⦃C : Scheme.{0}⦄ (z : C ⟶ V),
      (∃ h : C ⟶ T, h ≫ₘ i = z) ↔ z ≫ₘ j ≫ₘ r = z ≫ₘ q ≫ₘ x := by
  constructor
  · constructor
    intro C f l e
    apply hp.hom_ext
    · rw [← ei,← Category.assoc,e,Category.assoc]
    · rw [← ep,← Category.assoc,e,Category.assoc]
  intro C z
  constructor
  · rintro ⟨w,rfl⟩
    rw [Category.assoc,Category.assoc,← Category.assoc i,← Category.assoc i,ei,ep,hp.w]
  intro hz
  rw [← Category.assoc,← Category.assoc] at hz
  refine ⟨hp.lift _ _ hz,hy.hom_ext ?_ ?_⟩
  · rw [Category.assoc,ei,hp.lift_fst]
  · rw [Category.assoc,ep,hp.lift_snd]

#print axioms fiber_equation
end H4.Stacks433.Eq10
end
