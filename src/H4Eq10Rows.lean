import H4A3LocalFrames
import H4Eq8Window

/-! # 体の元を各茎へ送った斉次座標と二次関係 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.LM H4.Generic.Cycles H4.Generic.Cycles.Product H4.Stacks433.Homogeneous
open H4.LM.Corrected.Pencil.ImageChart H4.LM.Segre
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
variable {E : Type} [Field E]
variable {n : ℕ}
open Work.T04.Hyperplane
attribute [local instance] MvPolynomial.gradedAlgebra

def κ (p : X ⟶ Spec (.of k)) (x : X) : k →+* LocalRing x :=
  (X.presheaf.germ ⊤ x trivial).hom.comp ((Scheme.ΓSpecIso _).inv ≫ₘ p.appTop).hom

theorem κ_read (p : X ⟶ Spec (.of k)) (r : Y ⟶ X) (y : Y) (a : k) :
    (r.stalkMap y).hom (κ p (r y) a) = κ (r ≫ₘ p) y a := by
  simp only [κ,RingHom.comp_apply,Scheme.Hom.germ_stalkMap_apply,
    Scheme.Hom.comp_appTop,CommRingCat.hom_comp]
  rfl

theorem κ_spec (p : X ⟶ Spec (.of E)) (h : k →+* E) (x : X) (a : k) :
    κ (p ≫ₘ Spec.map (CommRingCat.ofHom h)) x a = κ p x (h a) := by
  let f := CommRingCat.ofHom h
  have e : (Scheme.ΓSpecIso (.of k)).inv ≫ₘ (Spec.map f).appTop =
      f ≫ₘ (Scheme.ΓSpecIso (.of E)).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso (.of E)).hom,Category.assoc,Category.assoc,
      Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  dsimp [f] at e
  simp only [κ,Scheme.Hom.comp_appTop,← Category.assoc,e]
  rfl

def constant (p : X ⟶ Spec (.of k)) (s : Fin (n+1) → k) : Family X n :=
  fun i x => κ p x (s i)

theorem constant_read (p : X ⟶ Spec (.of k)) (r : Y ⟶ X) (s : Fin (n+1) → k) :
    Homogeneous.read r (constant p s) = constant (r ≫ₘ p) s := by
  funext i y
  exact κ_read _ _ _ _

def On (p : X ⟶ Spec (.of k)) (s : Fin (n+1) → k) (a : Family X n) : Prop :=
  ∀ x, ∑ i, κ p x (s i) * a i x ^ 2 = 0

theorem On.read {p : X ⟶ Spec (.of k)} {s : Fin (n+1) → k} {a : Family X n}
    (h : On p s a) (r : Y ⟶ X) : On (r ≫ₘ p) s (Homogeneous.read r a) := by
  intro y
  simpa only [map_sum,map_mul,map_pow,map_zero,κ_read,Homogeneous.read] using
    congrArg (r.stalkMap y).hom (h (r y))

theorem on_generic [IsIntegral X] (p : X ⟶ Spec (.of k)) (s : Fin (n+1) → k)
    (f : X ⟶ projectiveSpace k n)
    (h : ∑ i, κ p (genericPoint X) (s i) * std f i (genericPoint X) ^ 2 = 0) :
    On p s (std f) := by
  let z := genericPoint X
  let a (y : X) := ∑ i, κ p y (s i) * std f i y ^ 2
  intro t
  have σ : z ⤳ t := genericPoint_specializes t
  have e (i : Fin (n+1)) : germ σ (std f i t) = (bundle f).ratioGerm σ * std f i z :=
    (sectionAt f i).at_generic σ
  have ec (c : k) : germ σ (κ p t c) = κ p z c := germ_of_section σ (show t ∈ (⊤ : X.Opens) from trivial) _
  have zero : germ σ (a t) = 0 := by
    calc
      _ = (bundle f).ratioGerm σ ^ 2 * a z := by
        simp only [a,map_sum,map_mul,map_pow,e,ec,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [show a z = 0 from h,mul_zero]
  obtain ⟨V,ht,b,hb⟩ := X.presheaf.exists_germ_eq (a t)
  rw [← hb,germ_of_section] at zero
  have zb : b = 0 := (map_eq_zero_iff _ (germ_injective_of_isIntegral X _ _)).mp zero
  change a t = 0
  rw [← hb,zb,map_zero]

#print axioms on_generic
end H4.Stacks433.Eq10
end
