import H4SeedGrFaceIdeal
import H4SeedGrLength

/-! # 係数空間の各一般ファイバーで最後の座標の主因子を計算する -/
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

namespace Faces
open Topology IsLocalRing
variable (x : z.Y) (d : ℕ)

def tip (d : ℕ) : A z d := by
  have := (rank z d).integral
  exact liftPoint (proj z d) x

theorem tip_over : proj z d (tip z x d) = x := by
  have := (rank z d).integral
  exact H4.Generic.Cycles.Flag.projection _ _

theorem tip_dim :
    (Order.height (tip z x d)).toNat = (Order.height x).toNat + d :=
  dimension_point (field i z) (rank z d) x

theorem on_base : proj z (d+1) (attach z d (tip z x d)) = x := by
  rw [← Scheme.Hom.comp_apply,attach_over,tip_over]

theorem before : attach z d (tip z x d) < tip z x (d+1) := by
  have := (rank z (d+1)).integral
  have le : attach z d (tip z x d) ≤ tip z x (d+1) :=
    (le_lift (proj z (d+1)) _ x).mpr (on_base z x d).le
  refine ⟨le,fun r => ?_⟩
  have eq := le_antisymm (Order.height_mono le) (Order.height_mono r)
  rw [closed_height] at eq
  have h := tip_dim z x (d+1)
  rw [← eq,tip_dim] at h
  omega

theorem mult_one :
    colength (before z x d).le (eqn z d (tip z x d)) = 1 := by
  have := (rank z d).integral
  refine length_one (attach z d) (proj z (d+1)) (tip z x d) (before z x d).le
    ((tip_over z x _).trans (on_base z x d).symm) ?_ _ (face_kernel z d _)
  rw [attach_over]
  apply (conditions_of_geometricallyReduced (proj z d)).localFiber
  rw [tip_over]
  rfl

def localCoord (y : A z (d+1)) : LocalRing y :=
  (A z (d+1)).presheaf.germ ⊤ _ trivial (AffineSpace.coord z.Y (Fin.last d))

theorem coord_unit (y : A z (d+1)) (h : y ∉ Set.range (attach z d)) :
    IsUnit (localCoord z d y) := by
  by_contra hn
  have e : (A z (d+1)).residue y (localCoord z d y) = 0 :=
    not_not.mp (fun he => hn ((residue_ne_zero_iff_isUnit _).mp he))
  let u := (A z (d+1)).fromSpecResidueField y
  have hu : u.appTop.hom (AffineSpace.coord z.Y (Fin.last d)) = 0 := by
    unfold u
    rw [residue_app,CommRingCat.hom_comp,RingHom.comp_apply]
    exact (congrArg _ e).trans (map_zero _)
  obtain ⟨v,hv,_⟩ := represents z d u hu
  let t := IsLocalRing.closedPoint ((A z (d+1)).residueField y)
  exact h ⟨v t,by rw [← Scheme.Hom.comp_apply,hv]; exact Scheme.fromSpecResidueField_apply _ _⟩

theorem only_face (y : A z (d+1)) (h : y ≤ tip z x (d+1)) (m : y ∈ Set.range (attach z d)) :
    y ≤ attach z d (tip z x d) := by
  have := (rank z d).integral
  obtain ⟨t,rfl⟩ := m
  have ht : proj z d t ≤ x := by
    have le : proj z (d+1) (attach z d t) ≤ proj z (d+1) (tip z x (d+1)) :=
      Specializes.map h (proj z (d+1)).continuous
    rwa [← Scheme.Hom.comp_apply,attach_over,tip_over] at le
  have a := Specializes.map ((le_lift (proj z d) t x).mpr ht) (attach z d).continuous
  exact a

theorem coordinate_divisor :
    ∃ u : (LocalRing (tip z x (d+1)))ˣ, u.val = localCoord z d (tip z x (d+1)) ∧
      LogModel.DivOf (tip z x (d+1)) u (Finsupp.single (attach z d (tip z x d)) (1:ℤ)) := by
  classical
  let s := tip z x (d+1)
  let t := attach z d (tip z x d)
  have hs : IsUnit (localCoord z d s) :=
    coord_unit z d s (fun m => (before z x d).not_ge (only_face z x d s le_rfl m))
  have ht : t ⋖ s := by
    apply cover_of_colength (before z x d) (a:=eqn z d (tip z x d))
    · have hh : eqn z d (tip z x d) ∈ RingHom.ker ((attach z d).stalkMap (tip z x d)).hom := by
        rw [face_kernel]; exact Ideal.subset_span (Set.mem_singleton _)
      exact le_maximalIdeal (RingHom.ker_ne_top _) hh
    · rw [mult_one]; decide
  refine ⟨hs.unit,rfl,?_,?_⟩
  · intro y hy
    have e : t = y := by
      by_contra hn
      exact hy (Finsupp.single_eq_of_ne (Ne.symm hn))
    exact e ▸ ht
  · intro y hy
    have eg : germ hy.1.le (localCoord z d y) = localCoord z d s :=
      germ_of_section hy.1.le (U:=⊤) trivial _
    by_cases e : t = y
    · subst y
      rw [Finsupp.single_eq_same]
      exact ⟨localCoord z d t,1,1,0,eg.symm ▸ hs,by simp,by simp [eg],
        mult_one z x d,by simp [colength],by simp⟩
    · have out : y ∉ Set.range (attach z d) := by
        intro m
        have le := only_face z x d y hy.1.le m
        exact hy.2 (show y < t from ⟨le,fun r => e (Specializes.antisymm le r).eq⟩) ht.1
      change HasOrder hy.1.le (localCoord z d s) _
      rw [Finsupp.single_eq_of_ne (Ne.symm e),← eg]
      exact order_zero_of_unit _ _ (coord_unit z d y out)

theorem principal_face :
    Principal (Finsupp.single (attach z d (tip z x d)) (1:ℤ)) := by
  obtain ⟨_,_,h⟩ := coordinate_divisor z x d
  exact h.principal

#print axioms mult_one
#print axioms principal_face
end Faces
end H4.Work.T05.OnFiber.Compactification
end
