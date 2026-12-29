import H4EulerPointTriangle

/-!
# 63 個の接方向

X と末尾の三成分は一つずつ ε を足す。Y の非対角成分だけは
対称位置に −ε を入れて直交性を保つ。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

namespace Motion
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}

abbrev base (F : Type) [Field F] : F →+* DualNumber F := TrivSqZeroExt.inlHom F F
abbrev reduce (F : Type) [Field F] : DualNumber F →+* F :=
  (TrivSqZeroExt.fstHom F F F).toRingHom

theorem base_reduce : (reduce F).comp (base F) = RingHom.id F := by ext; rfl

variable (F : Type) [Field F] (a : Slot)

def kick (b : Slot) : DualNumber F := if a = b then DualNumber.eps else 0

def move (i : Col) : Column (DualNumber F) where
  x j := (if j = i then 1 else 0) + kick F a (.left i j)
  y j := kick F a (.right i j) - kick F a (.right j i)
  z j := kick F a (.extra i j)

theorem kick_zero (b : Slot) : reduce F (kick F a b) = 0 := by
  unfold kick
  split <;> rfl

theorem fixed (i : Col) : Column.map (reduce F) (move F a i) = Column.axis F i := by
  simp only [Column.map,Column.axis,move,map_add,map_sub,kick_zero,sub_zero,add_zero,
    apply_ite (reduce F),map_one,map_zero]
  rfl

theorem nil (b d : Slot) : kick F a b * kick F a d = 0 := by
  have h (k : Slot) : kick F a k ∈ IsLocalRing.maximalIdeal (DualNumber F) :=
    LocalCut.dual_zero.mpr (kick_zero F a k)
  have e := Ideal.mul_mem_mul (h b) (h d)
  rw [← pow_two,LocalCut.dual_square] at e
  exact e

theorem xy (i j k : Col) :
    (move F a i).x k * (move F a j).y k =
      if k = i then (move F a j).y i else 0 := by
  by_cases e : k = i
  · subst k
    simp [move,add_mul,mul_sub,nil]
  simp [move,e,mul_sub,nil]

theorem pairing (d : Fin 3 → DualNumber F) (i j : Col) :
    Column.pair d (move F a i) (move F a j) = 0 := by
  have yz (k : Col) : (move F a i).y k * (move F a j).x k =
      if k = j then (move F a i).y j else 0 := by rw [mul_comm,xy]
  have zz (k : Fin 3) : d k * (move F a i).z k * (move F a j).z k = 0 := by
    rw [mul_assoc]
    simp [move,nil]
  simp only [Column.pair,xy,yz,Finset.sum_add_distrib,zz,Finset.sum_const_zero]
  simp [move]

#print axioms fixed
#print axioms pairing
end Motion

namespace Motion
variable (F : Type) [Field F] (a : Slot)

theorem coordinates (ha : a ∈ Slot.all) (b : Slot) (hb : b ∈ Slot.all) :
    b.param (move F a b.col) = kick F a b := by
  cases b with
  | left i j =>
    have e : j ≠ i := by simpa [Slot.all,Slot.in_left,Slot.squares] using hb
    simp [Slot.param,Slot.col,move,e]
  | right i j =>
    have e : i < j := by simpa [Slot.all,Slot.in_right,Slot.squares] using hb
    have ne : a ≠ Slot.right j i := by
      rintro rfl
      exact (not_lt_of_ge e.le) (by simpa [Slot.all,Slot.in_right,Slot.squares] using ha)
    simp [Slot.param,Slot.col,move,kick,ne]
  | extra => rfl

theorem detects (ha : a ∈ Slot.all) : a.param (move F a a.col) = DualNumber.eps := by
  rw [coordinates F a ha a ha,kick,if_pos rfl]

theorem kills (ha : a ∈ Slot.all) (b : Slot) (hb : b ∈ Slot.all) (ne : a ≠ b) :
    b.param (move F a b.col) = 0 := by
  rw [coordinates F a ha b hb,kick,if_neg ne]

end Motion

#print axioms Motion.detects
#print axioms Motion.kills

end H4.Stacks433.Two.Ground.PointCut
end
