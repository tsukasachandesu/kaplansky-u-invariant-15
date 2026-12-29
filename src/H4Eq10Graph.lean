import H4Eq10Axes
import H4Eq10Rule

/-! # 指定軸を固定する三角座標変換 -/
noncomputable section
open Kap15 H4.Stacks433.TowerDelta
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
variable {k R S : Type} [Field k] [CommRing R] [CommRing S]
open Transverse

abbrev Param := (Fin 4 × Fin 8) ⊕ (Fin 4 × Fin 4) ⊕ Fin 3
abbrev Short := Fin 8 ⊕ Fin 3
abbrev Compare := Short ⊕ Fin 3
def mAt {A : Type} (t : Param → A) (i : Fin 4) (j : Fin 8) := t (.inl (i,j))
def bAt {A : Type} (t : Param → A) (i j : Fin 4) := t (.inr (.inl (i,j)))
def cAt {A : Type} (t : Param → A) (i : Fin 3) := t (.inr (.inr i))
def params {A : Type} (m : Fin 4 → Fin 8 → A) (b : Fin 4 → Fin 4 → A) (c : Fin 3 → A) :
    Param → A := Sum.elim (Function.uncurry m) (Sum.elim (Function.uncurry b) c)

def wAt (a : Axis → R) (t : Param → R) (l : Fin 8) :=
  a (az l) - Graph.z (mAt t) (a ∘ ax) l

def corr (d : Fin 8 → R) (m : Fin 4 → Fin 8 → R) (w : Fin 8 → R) (i : Fin 4) :=
  2 * ∑ l, d l * m i l * w l

def vAt (d : Fin 8 → R) (a : Axis → R) (t : Param → R) (j : Fin 4) :=
  a (ay j) - Graph.y d (mAt t) (bAt t) (a ∘ ax) j + corr d (mAt t) (wAt a t) j

def move (d : Fin 8 → R) (a : Axis → R) (t : Param → R) : Axis → R :=
  put (a ∘ ax) (vAt d a t) (wAt a t)

theorem move_map (u : R →+* S) (d : Fin 8 → R) (a : Axis → R) (t : Param → R) :
    u ∘ move d a t = move (u ∘ d) (u ∘ a) (u ∘ t) := by
  funext j
  rcases j with i|i|l <;>
    simp [move,put,vAt,wAt,corr,ax,ay,az,Graph.y,Graph.z,mAt,bAt,map_ofNat]

theorem move_scale (d : Fin 8 → R) (a : Axis → R) (t : Param → R) (r : R) (i : Axis) :
    move d (fun j => a j * r) t i = move d a t i * r := by
  have z (l : Fin 8) : Graph.z (mAt t) (fun j => a (ax j) * r) l =
      Graph.z (mAt t) (a ∘ ax) l * r := by
    simp only [Graph.z,Finset.sum_mul,Function.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  have w (l) : wAt (fun j => a j * r) t l = wAt a t l * r := by
    simp only [wAt,Function.comp_def,sub_mul,z]
  rcases i with i|i|l
  · rfl
  · change vAt d (fun j => a j * r) t i = vAt d a t i * r
    simp only [vAt,corr,Graph.y,Function.comp_def,z,w,add_mul,sub_mul,Finset.sum_mul]
    congr 1
    · congr 2
      · exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    rw [mul_assoc,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  · exact w l

def motion (d : Fin 8 → k) : LinearRows k Axis Param Axis where
  run f a t := move (f ∘ d) a t
  map u f a t i := congrFun (move_map u (f ∘ d) a t) i
  scale _ _ _ _ _ := move_scale ..

theorem move_quad (d : Fin 8 → R) (a : Axis → R) (t : Param → R) :
    quad d (move d a t) = quad d a := by
  let x := a ∘ ax
  let m := mAt t
  let w := wAt a t
  have z (l) : a (az l) = Graph.z m x l + w l := by
    exact (add_sub_cancel _ _).symm
  have e : ∑ j, x j * corr d m w j = ∑ l, 2 * d l * Graph.z m x l * w l := by
    simp only [corr,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by
      rw [Graph.z,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hw : ∑ l, d l * a (az l) ^ 2 =
      (∑ l, d l * Graph.z m x l ^ 2) + (∑ l, 2 * d l * Graph.z m x l * w l) +
      ∑ l, d l * w l ^ 2 := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [z]; ring
  have hy := Graph.isotropic d m (bAt t) x
  change (∑ j, x j * (a (ay j) - Graph.y d m (bAt t) x j + corr d m w j)) +
    ∑ l, d l * w l ^ 2 = (∑ j, x j * a (ay j)) + ∑ l, d l * a (az l) ^ 2
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,e,hw]
  rw [eq_neg_of_add_eq_zero_left hy]
  ring

#print axioms motion
#print axioms move_quad
end H4.Stacks433.Eq10
end
