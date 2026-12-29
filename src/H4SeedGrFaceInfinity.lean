import H4SeedGrFaceOrder
import H4SeedGrFaceCuts

/-!
# 既選列の座標旗を無限遠へ移す

隣の面はアフィン部で最後の係数の主因子である。
この関数を上の面の射影閉包で計算し、極側との差を整数で取る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.LM.LogModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 770000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

namespace Faces
open Topology

section
variable {U X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
  (j : U ⟶ X) [IsOpenImmersion j]

theorem extend_divisor {s t : U} {u : (LocalRing s)ˣ}
    (h : DivOf s u (Finsupp.single t (1:ℤ))) :
    ∃ w : H4.Generic.Cycles.Cycle X, Principal w ∧
      (∀ y, w y ≠ 0 → y ⋖ j s) ∧ onOpen j w = Finsupp.single t 1 := by
  obtain ⟨a,ha⟩ := (show Function.Surjective (closedStalk j s) from j.stalkMap_surjective s) u.val
  have unit := (isUnit_map_iff (closedStalk j s) a).mp (ha.symm ▸ u.isUnit)
  obtain ⟨w,hw,ho⟩ := finiteDivisors_of_noetherian X _ _ unit
  refine ⟨w,⟨j s,a,unit,hw,ho⟩,hw,?_⟩
  ext y
  change w (j y) = _
  by_cases e : y ⋖ s
  · have h' := (open_order j e.1.le _ _).mp (ho _ ((open_covBy j).mpr e))
    rw [ha] at h'
    exact order_unique e.1.le h' (h.2 y e)
  · rw [not_ne_iff.mp (fun hn => e ((open_covBy j).mp (hw (j y) hn))),
        not_ne_iff.mp (fun hn => e (h.1 y hn))]
end

def embedFace (d : ℕ) : A z d ⟶ totalSpace i z := insert z d ≫ b i z

theorem at_tip (x : z.Y) (d : ℕ) : affine z (embedFace z d (tip z x d)) = point z x d := rfl

theorem face_at_infinity (x : z.Y) (d : ℕ) (hd : d < i.val) :
    ∃ c : H4.Generic.Cycles.Cycle (infinity z),
      (∀ v, c v ≠ 0 → boundary z v ⋖ point z x (d+1)) ∧
      Principal (Finsupp.single (point z x d) 1 - closedCycle (boundary z) c) ∧
      closedPush (boundary z) 0 (cl 0 c) = prime 0 (point z x d) := by
  have := closed_insert z hd
  have closed : IsClosedImmersion (embedFace z (d+1)) := by unfold embedFace; infer_instance
  obtain ⟨u,_,hu⟩ := coordinate_divisor z x d
  have h := H4.LM.PrincipalNorm.of_closed (embedFace z (d+1)) _ u _ hu
  rw [if_pos (H4.LM.height_closed _ _),H4.LM.directImage_closed] at h
  obtain ⟨v,_,hv⟩ := h
  obtain ⟨w,hw,supp,eq⟩ := extend_divisor (affine z) hv
  have inc : embedFace z (d+1) (attach z d (tip z x d)) = embedFace z d (tip z x d) := by
    rw [← Scheme.Hom.comp_apply,embedFace,← Category.assoc,attach_insert]
    rfl
  rw [inc] at eq
  let r := Finsupp.single (point z x d) (1:ℤ) - w
  let c := Finsupp.comapDomain.addMonoidHom (boundary z).isEmbedding.injective r
  have outside (y : totalSpace i z) : r (affine z y) = 0 := by
    have e := DFunLike.congr_fun ((onOpen_single (affine z) (embedFace z d (tip z x d)) 1).trans
      eq.symm) y
    exact sub_eq_zero.mpr e
  have rep : closedCycle (boundary z) c = r := by
    ext y
    by_cases hy : y ∈ Set.range (boundary z)
    · obtain ⟨v,rfl⟩ := hy
      rw [closedCycle_apply]; rfl
    · obtain ⟨v,rfl⟩ := not_not.mp (mt (outside_iff z y).mp hy)
      rw [closedCycle_outside _ _ _ hy,outside]
  have pr : Principal (Finsupp.single (point z x d) 1 - closedCycle (boundary z) c) := by
    rw [rep,show r = Finsupp.single (point z x d) (1:ℤ) - w from rfl,sub_sub_cancel]
    exact hw
  refine ⟨c,?_,pr,?_⟩
  · intro v h
    apply supp
    intro he
    have ne : boundary z v ≠ point z x d := fun e =>
      (outside_iff z _).mpr ⟨v,e⟩ ⟨_,at_tip z x d⟩
    apply h
    change r (boundary z v) = 0
    rw [show r = Finsupp.single (point z x d) (1:ℤ) - w from rfl,Finsupp.sub_apply,Finsupp.single_eq_of_ne ne,he,sub_zero]
  · have eq := cl_principal 0 pr
    rw [map_sub,sub_eq_zero] at eq
    exact eq.symm

#print axioms face_at_infinity
end Faces
end H4.Work.T05.OnFiber.Compactification
end
