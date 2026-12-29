import H4SeedGrProjectDegree

/-!
# 既選列の係数が全て 0 の点の閉包

全ての段で係数空間の原点から閉切断を構成する。
第零段の従属な部分空間はちょうどこの切断になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.LM
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 770000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)


def origin : z.Y ⟶ sub i z :=
  (subSquare z).lift (AffineSpace.homOfVector z.map
    (fun _ : Fin i.val => (0 : Γ(z.Y, ⊤)))) (𝟙 _) (by
      rw [AffineSpace.homOfVector_over,Category.id_comp])

theorem origin_over : (origin z ≫ w i z) = 𝟙 z.Y := (subSquare z).lift_snd .. 

def center : z.Y ⟶ closure z := origin z ≫ b i z ≫ affine z

theorem center_over : (center z ≫ projective z) = 𝟙 z.Y := by
  rw [center,Category.assoc,Category.assoc,over_stage]
  exact origin_over z

instance center_closed : IsClosedImmersion (center z) := by
  have : IsClosedImmersion (center z ≫ projective z) := by rw [center_over]; infer_instance
  exact IsClosedImmersion.of_comp (center z) (projective z)

theorem center_one (x : z.Y) (m : ℤ) :
    directImage (projective z) (Finsupp.single (center z x) m) = Finsupp.single x m := by
  rw [← directImage_closed,← AddMonoidHom.comp_apply,← directImage_comp,center_over,directImage_id]
  rfl

theorem center_degree (x : z.Y) : (projective z).residueDegree (center z x) = 1 := by
  have he := H4.LM.residueDegree_comp (center z) (projective z) x
  rw [center_over,H4.LM.residueDegree_closed,H4.LM.residueDegree_closed,one_mul] at he
  exact he.symm

theorem origin_inv (h : i.val = 0) : (w i z ≫ origin z) = 𝟙 _ := by
  apply (subSquare z).hom_ext
  · apply AffineSpace.hom_ext
    · rw [Category.id_comp,Category.assoc,(subSquare z).w,Category.assoc,← Category.assoc (origin z),
        origin_over,Category.id_comp]
    · intro j
      exact False.elim (by have := j.isLt; omega)
  · rw [Category.assoc,origin_over,Category.comp_id,Category.id_comp]

theorem plane_zero (h : i.val = 0) (x : z.Y) : plane z x = center z x := by
  have := (rankSub z).integral
  have he : origin z x = liftPoint (w i z) x := by
    have hh := congrArg (fun f : sub i z ⟶ sub i z => f (liftPoint (w i z) x)) (origin_inv z h)
    change (w i z ≫ origin z) (liftPoint (w i z) x) = liftPoint (w i z) x at hh
    rw [Scheme.Hom.comp_apply,H4.Generic.Cycles.Flag.projection] at hh
    exact hh
  rw [plane,dependentPoint,center,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,he]

theorem plane_image (x : z.Y) (m : ℤ) :
    directImage (projective z) (Finsupp.single (plane z x) m) =
      if i.val = 0 then Finsupp.single x m else 0 := by
  split
  · rename_i h; rw [plane_zero z h,center_one]
  · rename_i h; exact plane_drop z (Nat.pos_of_ne_zero h) _ _

#print axioms center_one
#print axioms plane_image
end H4.Work.T05.OnFiber.Compactification
end
