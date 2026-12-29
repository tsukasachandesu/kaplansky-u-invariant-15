import H4SeedGrCenter
import H4SeedGrFaces

/-! # 射影閉包内の座標旗の各点の次元と順像 -/
noncomputable section
open Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.LM
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 770000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)


namespace Faces
def point (x : z.Y) (d : ℕ) : closure z := by
  have := (rank z d).integral
  exact affine z (b i z (insert z d (liftPoint (proj z d) x)))

theorem above (x : z.Y) (d : ℕ) : projective z (point z x d) = x := by
  have := (rank z d).integral
  rw [point,← Scheme.Hom.comp_apply,over_stage,← Scheme.Hom.comp_apply]
  change w i z (insert z d _) = _
  rw [← Scheme.Hom.comp_apply,insert_over,H4.Generic.Cycles.Flag.projection]

theorem dim (x : z.Y) (d : ℕ) (h : d ≤ i.val) :
    (Order.height (point z x d)).toNat = (Order.height x).toNat + d := by
  have := (rank z d).integral
  have := closed_insert z h
  rw [point,height_open (projective z ≫ field i z),closed_height,closed_height]
  exact dimension_point (field i z) (rank z d) x

theorem top (x : z.Y) : point z x i.val = plane z x := by
  have := (rank z i.val).integral
  have := (rankSub z).integral
  have eq : insert z i.val (liftPoint (proj z i.val) x) = liftPoint (w i z) x := by
    refine (Specializes.antisymm ?_ ?_).eq.symm
    · change insert z i.val (liftPoint (proj z i.val) x) ≤ liftPoint (w i z) x
      apply (le_lift (w i z) _ _).mpr
      rw [← Scheme.Hom.comp_apply,insert_over,H4.Generic.Cycles.Flag.projection]
    · have le : forget z (le_refl i.val) (liftPoint (w i z) x) ≤ liftPoint (proj z i.val) x := by
        apply (le_lift _ _ _).mpr
        rw [← Scheme.Hom.comp_apply,forget_over,H4.Generic.Cycles.Flag.projection]
      have t := Specializes.map le (insert z i.val).continuous
      rw [← Scheme.Hom.comp_apply,identity] at t
      exact t
  rw [point,plane,dependentPoint,eq]

theorem bottom (x : z.Y) : point z x 0 = center z x := by
  have := (rank z 0).integral
  have h : insert z 0 = (proj z 0 ≫ origin z) := by
    apply (subSquare z).hom_ext
    · apply AffineSpace.hom_ext
      · rw [Category.assoc,Category.assoc,(subSquare z).w,← Category.assoc,insert_over,
          Category.assoc,← Category.assoc (origin z),origin_over,Category.id_comp]
      · intro j
        change (insert z 0 ≫ coeff z).appTop.hom (AffineSpace.coord a.X j) = _
        rw [coord,pad,dif_neg (Nat.not_lt_zero _),Category.assoc]
        rw [show (origin z ≫ pullback.snd (t i z) (chosen i a).b) =
          AffineSpace.homOfVector z.map (fun _ : Fin i.val => (0 : Γ(z.Y, ⊤)))
          from (subSquare z).lift_fst ..]
        rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,AffineSpace.homOfVector_appTop_coord]
        exact (map_zero _).symm
    · rw [insert_over,Category.assoc,origin_over,Category.comp_id]
  rw [point,h,Scheme.Hom.comp_apply,H4.Generic.Cycles.Flag.projection,
    center,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]

theorem image (x : z.Y) (d : ℕ) (h : d ≤ i.val) (m : ℤ) :
    directImage (projective z) (Finsupp.single (point z x d) m) =
      if d = 0 then Finsupp.single x m else 0 := by
  by_cases hd : d = 0
  · subst d; rw [bottom,center_one,if_pos rfl]
  · have e := dim z x d h
    rw [if_neg hd,directImage_single,above,if_neg (fun he => by rw [he] at e; omega),
      mul_zero,Finsupp.single_zero]

#print axioms image
#print axioms top
end Faces
end H4.Work.T05.OnFiber.Compactification
end
