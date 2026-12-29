import H4A5Parameter
import H4A5FiberIdeal

/-! # A5　法方向の一次式は閉部分の射影束の上で消える -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000


open H4.Generic Hironaka Topology IsLocalRing
namespace Conormal
variable {k : Type} [Field k] {n m : ℕ}

open KaehlerDifferential
variable {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {W : Source p}
    {l : Line W.Y} {c : Component p W} {t : (frames l).Section}
    (ht : Good c t)

include ht in
theorem differential_zero (y j : c.D.Y) (h : c.i y ∈ l.chart (c.i j)) :
    letI := stalkAlgebra k (c.D.f ≫ₘ p) y
    D k _ (c.D.Y.presheaf.germ (c.i ⁻¹ᵁ l.chart (c.i j)) y h
      (c.i.app _ (t.coord (c.i j)))) = 0 := by
  let _ := stalkAlgebra k (W.f ≫ₘ p) (c.i y)
  let _ := stalkAlgebra k (c.D.f ≫ₘ p) y
  let _ := (c.i.stalkMap y).hom.toAlgebra
  have := stalk_tower c y
  let a := W.Y.presheaf.germ (l.chart (c.i j)) (c.i y) h (t.coord (c.i j))
  let q := mapBaseChange k (LocalRing (c.i y)) (LocalRing y)
  have eq : q (df k (LocalRing y) a) = 0 := by
    obtain ⟨G,hG⟩ := covered (c.D.f ≫ₘ p) y
    obtain ⟨b,hb⟩ := G.at_stalk _ hG
    apply b.repr.injective
    rw [map_zero]
    ext j'
    exact (((ht y).1 j h).2.1 _).mpr ⟨b.coord j',rfl⟩
  unfold q df at eq
  rw [mapBaseChange_tmul,map_D,one_smul] at eq
  change D k _ (c.i.stalkMap y a) = 0 at eq
  unfold a at eq
  rw [c.i.germ_stalkMap_apply] at eq
  exact eq

variable (M : Models p)

/-- 商直線における法方向の値。 -/
def linear (t : (frames l).Section) (j : c.D.Y) (z : (M W).1.space.Y)
    (h : (M W).1.space.f z ∈ l.chart (c.i j)) : LocalRing z :=
  evaluate (W.f ≫ₘ p) _ (M W).1.quotient.d _ (t.coord (c.i j)) z h

variable [CharZero k] [Smooth p]
include ht in
theorem on_image (z : (M c.D).1.space.Y) (j : c.D.Y)
    (hz : (M W).1.space.f (cutMap M c z) ∈ l.chart (c.i j)) :
    ¬ IsUnit (linear (c:=c) M t j (cutMap M c z) hz) := by
  let B := (M c.D).1
  let A := (M W).1
  let y := B.space.f z
  let r := cutMap M c
  let U := l.chart (c.i j)
  have h : c.i y ∈ U := by
    change (B.space.f ≫ₘ c.i) z ∈ U
    rw [← (exists_cut_map M c).choose_spec.2.1]
    exact hz
  obtain ⟨u,hu⟩ := cutMap_induced M c z
  have e := hu (some ⟨U,t.coord (c.i j)⟩)
  rw [ClosedLift.liftTest,Raw.eval (Raw.ofDirection B.quotient) (c.i.app U (t.coord (c.i j))) z h,
    Raw.eval (O:=U) (Raw.ofDirection (M W).1.quotient) (t.coord (c.i j)) (cutMap M c z) hz] at e
  change evaluate (c.D.f ≫ₘ p) _ B.quotient.d (c.i ⁻¹ᵁ U)
    (c.i.app U (t.coord (c.i j))) z h = u.val *
      (r.stalkMap z).hom (linear (c:=c) M t j (r z) hz) at e
  let _ := stalkAlgebra k (c.D.f ≫ₘ p) ((B.space.f ≫ₘ 𝟙 c.D.Y) z)
  let _ := ((B.space.f ≫ₘ 𝟙 c.D.Y).stalkMap z).hom.toAlgebra
  have zero : evaluate (c.D.f ≫ₘ p) _ B.quotient.d (c.i ⁻¹ᵁ U)
      (c.i.app U (t.coord (c.i j))) z h = 0 := by
    unfold evaluate df
    erw [differential_zero ht y j h,TensorProduct.tmul_zero,map_zero]
  intro unit
  have bad : IsUnit (evaluate (c.D.f ≫ₘ p) _ B.quotient.d (c.i ⁻¹ᵁ U)
      (c.i.app U (t.coord (c.i j))) z h) :=
    by rw [e]; exact u.isUnit.mul (unit.map (r.stalkMap z).hom)
  exact bad.ne_zero zero

#print axioms on_image

end Conormal
end H4.Stacks433.A5
end
