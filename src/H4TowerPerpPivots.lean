import H4TowerPerpGlue
import H4EulerFiveAtlas

/-! # 六つの座標を指定したまま無限遠の超平面へ制限する

Head.in_frame と H4EulerFiveAtlas の制限の証明から
表現に使った座標を残す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.Work.T06
open H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Perp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open H4.Stacks433.Homogeneous H4.Stacks433.EulerGeometry.Polar H4.Stacks433
variable {X Y T D Z : Scheme.{0}} {n : ℕ}
open Homogeneous.Head
local infixr:80 " ≫ₐ " => CategoryStruct.comp
theorem reduce_coordinates {U : Scheme.{0}} {q : Z ⟶ U} {s : Family Z (n+1)}
    (rep : Homogeneous.Represents q s)
    (j : Y ⟶ Z) [Mono j] (zero : Homogeneous.read j s 0 = 0)
    (lift : ∀ {R : Scheme.{0}} (f : R ⟶ Z), Homogeneous.read f s 0 = 0 → ∃ g : R ⟶ Y, (g ≫ₐ j) = f) :
    Homogeneous.Represents (j ≫ₐ q) (Head.rest (Homogeneous.read j s)) := by
  intro T f D v hv gen
  obtain ⟨b,⟨hb,sb⟩,unique⟩ := rep T f D (prepend v) (prep_regular hv) (prep_spans gen)
  obtain ⟨a,ha⟩ := lift b (zero_same sb.symm rfl)
  refine ⟨a,⟨by rw [← Category.assoc,ha,hb],?_⟩,?_⟩
  · have w := rest_same sb
    rw [rest_prepend,← ha,Homogeneous.read_comp] at w
    exact w
  rintro c ⟨hc,sc⟩
  apply (cancel_mono j).mp
  rw [ha]
  apply unique
  refine ⟨by rw [Category.assoc,hc],?_⟩
  rw [Homogeneous.read_comp]
  have e : Homogeneous.read c (Homogeneous.read j s) 0 = 0 := by
    funext x
    rw [Homogeneous.read,zero,Pi.zero_apply,map_zero,Pi.zero_apply]
  have h : Same v (rest (Homogeneous.read c (Homogeneous.read j s))) := sc
  exact (prep_same h).trans (by rw [prepend_rest e]; exact Same.refl _)


variable (j : Y ⟶ Z) [Mono j] (p : Z ⟶ X) (u : T ⟶ X)
theorem cut_coordinates {s : Family (pullback p u) (n+1)}
    (rep : Homogeneous.Represents (pullback.snd p u) s)
    (coord : ∀ {R : Scheme.{0}} (b : R ⟶ pullback p u), Homogeneous.read b s 0 = 0 ↔
      ∃ a : R ⟶ Y, (a ≫ₐ j) = b ≫ₐ pullback.fst p u) :
    Homogeneous.Represents (pullback.snd (j ≫ₐ p) u)
      (Head.rest (Homogeneous.read (pullback.lift (pullback.fst (j ≫ₐ p) u ≫ₐ j)
        (pullback.snd (j ≫ₐ p) u) (by rw [Category.assoc]; exact pullback.condition)) s)) := by
  let A := pullback.fst (j ≫ₐ p) u
  let B := pullback.snd (j ≫ₐ p) u
  let a := pullback.fst p u
  let b := pullback.snd p u
  have eq : (A ≫ₐ j) ≫ₐ p = B ≫ₐ u := by rw [Category.assoc]; exact pullback.condition
  let i := pullback.lift (A ≫ₐ j) B eq
  have ia : i ≫ₐ a = A ≫ₐ j := pullback.lift_fst ..
  have ib : i ≫ₐ b = B := pullback.lift_snd ..
  have : Mono i := by
    constructor
    intro R f g e
    apply pullback.hom_ext
    · apply (cancel_mono j).mp
      change (f ≫ₐ A) ≫ₐ j = (g ≫ₐ A) ≫ₐ j
      rw [Category.assoc,Category.assoc,← ia,← Category.assoc,e,Category.assoc]
    · change f ≫ₐ B = g ≫ₐ B
      rw [← ib,← Category.assoc,e,Category.assoc]
  have zero : Homogeneous.read i s 0 = 0 := (coord i).mpr ⟨A,ia.symm⟩
  have lift {R : Scheme.{0}} (f : R ⟶ pullback p u) (h : Homogeneous.read f s 0 = 0) :
      ∃ g, g ≫ₐ i = f := by
    obtain ⟨w,hw⟩ := (coord f).mp h
    have l : w ≫ₐ j ≫ₐ p = (f ≫ₐ b) ≫ₐ u := by
      rw [← Category.assoc,hw,Category.assoc,pullback.condition,Category.assoc]
    let g := pullback.lift w (f ≫ₐ b) l
    have ga : g ≫ₐ A = w := pullback.lift_fst ..
    have gb : g ≫ₐ B = f ≫ₐ b := pullback.lift_snd ..
    refine ⟨g,pullback.hom_ext ?_ ?_⟩
    · change (g ≫ₐ i) ≫ₐ a = _
      rw [Category.assoc,ia,← Category.assoc,ga,hw]
    change (g ≫ₐ i) ≫ₐ b = _
    rw [Category.assoc,ib,gb]
  have w := reduce_coordinates rep i zero lift
  rw [ib] at w
  exact w

#print axioms reduce_coordinates
#print axioms cut_coordinates
end H4.Stacks433.Perp
end
