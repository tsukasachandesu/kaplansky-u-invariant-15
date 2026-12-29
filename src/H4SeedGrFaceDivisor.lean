import H4SeedGrFlagPoints
import H4Work05Closed

/-!
# 旗の相続く二項の間の超平面

任意の試験スキーム上で、最後の係数の零点を表現する射を作る。
射影閉包側でも下の面の一般点は上の面の余次元一の特殊化となる。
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

namespace Faces
open Topology
variable (d : ℕ)

def row (j : Fin (d+1)) : Γ(A z d, ⊤) :=
  if h : j.val < d then AffineSpace.coord z.Y (⟨j.val,h⟩ : Fin d) else 0

def attach : A z d ⟶ A z (d+1) := AffineSpace.homOfVector (proj z d) (row z d)

theorem attach_over : (attach z d ≫ proj z (d+1)) = proj z d :=
  AffineSpace.homOfVector_over ..

theorem attach_coord (j : Fin (d+1)) :
    (attach z d).appTop.hom (AffineSpace.coord z.Y j) = row z d j :=
  AffineSpace.homOfVector_appTop_coord ..

theorem attach_last :
    (attach z d).appTop.hom (AffineSpace.coord z.Y (Fin.last d)) = 0 := by
  rw [attach_coord,row,dif_neg (show ¬ (Fin.last d).val < d from lt_irrefl _)]

theorem represents {T : Scheme.{0}} (u : T ⟶ A z (d+1))
    (e : u.appTop.hom (AffineSpace.coord z.Y (Fin.last d)) = 0) :
    ∃! v : T ⟶ A z d, (v ≫ attach z d) = u := by
  let f := u ≫ proj z (d+1)
  let c := fun j : Fin d => u.appTop.hom (AffineSpace.coord z.Y j.castSucc)
  let v := AffineSpace.homOfVector f c
  have eq : (v ≫ attach z d) = u := by
    apply AffineSpace.hom_ext
    · change ((v ≫ attach z d) ≫ proj z (d+1)) = _
      rw [Category.assoc,attach_over]
      exact AffineSpace.homOfVector_over ..
    · intro j
      rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,attach_coord,row]
      split
      · exact AffineSpace.homOfVector_appTop_coord f c _
      · rename_i h
        rw [map_zero,show j = Fin.last d from Fin.ext (by simp; omega),e]
  refine ⟨v,eq,?_⟩
  intro v' ev
  have same := ev.trans eq.symm
  apply AffineSpace.hom_ext
  · have he := congrArg (fun g => g ≫ proj z (d+1)) same
    simpa only [Category.assoc,attach_over] using he
  · intro j
    have he := congrArg (fun g : T ⟶ A z (d+1) =>
      g.appTop.hom (AffineSpace.coord z.Y j.castSucc)) same
    simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,attach_coord,row,
      dif_pos (show j.castSucc.val < d from j.isLt)] at he
    exact he

instance attach_closed : IsClosedImmersion (attach z d) :=
  Plucker.closed_zero _ (fun _ : Unit => AffineSpace.coord z.Y (Fin.last d))
    (fun _ => attach_last z d) (fun u e => represents z d u (e ()))

theorem attach_insert : (attach z d ≫ insert z (d+1)) = insert z d := by
  apply (subSquare z).hom_ext
  · apply AffineSpace.hom_ext
    · rw [Category.assoc,(subSquare z).w,Category.assoc,← Category.assoc (insert z (d+1)),
        insert_over,← Category.assoc,attach_over,Category.assoc (insert z d),(subSquare z).w,← Category.assoc,insert_over]
    · intro j
      change ((attach z d ≫ insert z (d+1)) ≫ coeff z).appTop.hom (AffineSpace.coord a.X j) =
        (insert z d ≫ coeff z).appTop.hom _
      rw [Category.assoc,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,coord,coord,pad]
      split
      · rw [attach_coord,row,pad]
      · rename_i h
        rw [map_zero,pad,dif_neg (by omega)]
  · rw [Category.assoc,insert_over,attach_over,insert_over]

theorem nested (x : z.Y) : point z x d ≤ point z x (d+1) := by
  have := (rank z d).integral
  have := (rank z (d+1)).integral
  have h : attach z d (liftPoint (proj z d) x) ≤ liftPoint (proj z (d+1)) x := by
    apply (le_lift _ _ _).mpr
    rw [← Scheme.Hom.comp_apply,attach_over,H4.Generic.Cycles.Flag.projection]
  have e := Specializes.map h (insert z (d+1)).continuous
  rw [← Scheme.Hom.comp_apply,attach_insert] at e
  have hh := Specializes.map (Specializes.map e (b i z).continuous) (affine z).continuous
  exact hh

theorem adjacent (x : z.Y) (hd : d < i.val) : point z x d ⋖ point z x (d+1) := by
  have a := dim z x d hd.le
  have b := dim z x (d+1) hd
  have lt {u v : closure z} (h : u < v) :
      (Order.height u).toNat < (Order.height v).toNat := by
    have le := Order.height_add_one_le h
    rw [ResidueHeight.tr_point (projective z ≫ field i z) u,
      ResidueHeight.tr_point (projective z ≫ field i z) v] at le ⊢
    simp only [ENat.toNat_natCast]
    exact_mod_cast le
  refine ⟨⟨nested z d x,fun h => ?_⟩,?_⟩
  · have eq := (Specializes.antisymm h (nested z d x)).eq
    rw [eq] at a
    omega
  · intro y hy he
    have := lt hy
    have := lt he
    omega

#print axioms attach_closed
#print axioms adjacent
end Faces
end H4.Work.T05.OnFiber.Compactification
end
