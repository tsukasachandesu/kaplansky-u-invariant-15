import H4TowerPlaneGraph
import H4TowerPlaneRows

/-! # 動く平面を固定平面に移す直交変換
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open IsLocalRing
abbrev Ix := Fin 7
abbrev Param := (Ix × Fin 1) ⊕ (Ix × Ix)
namespace Shift
variable {R S : Type} [CommRing R] [CommRing S] (a : Param → R) (w : R) (x v : Ix → R)

def m (j : Ix) (l : Fin 1) := a (.inl (j,l))
def b (j l : Ix) := a (.inr (j,l))
def short := w - H4.Tower.Plane.z (m a) x 0
def long (j : Ix) := v j -
  (H4.Tower.Plane.y (fun _ => 1) (m a) (b a) x j - 2 * m a j 0 * short a w x)

theorem quad (h : (∑ j, x j * v j) + w ^ 2 = 0) :
    (∑ j, x j * long a w x v j) + (short a w x)^2 = 0 := by
  have z := H4.Tower.Plane.double_equation (n₂:=0) (fun _ => (1:R)) (m a) (b a) (short a w x) x
  have e : H4.Tower.Plane.z (m a) x 0 + short a w x = w := by unfold short; ring
  rw [Fin.sum_univ_one,Pi.single_eq_same,e] at z
  simp only [mul_one,one_mul] at z
  simp only [long,mul_sub (x _ ) (v _) _,Finset.sum_sub_distrib]
  linear_combination h - z

theorem nonzero [IsLocalRing R] (h : (∑ j, x j * v j) + w ^ 2 = 0)
    (nz : (∀ j, ¬ IsUnit (v j)) → ∃ j, IsUnit (x j))
    (bad : ∀ j, ¬ IsUnit (long a w x v j)) : ∃ j, IsUnit (x j) := by
  by_contra! hn
  let J := maximalIdeal R
  have em j : long a w x v j ∈ J := (mem_maximalIdeal _).mpr (bad j)
  have ex j : x j ∈ J := (mem_maximalIdeal _).mpr (hn j)
  have ez : H4.Tower.Plane.z (m a) x 0 ∈ J :=
    J.sum_mem (fun j _ => J.mul_mem_right _ (ex j))
  have ew : w ∈ J := by
    apply Ideal.IsPrime.mem_of_pow_mem inferInstance 2
    rw [eq_neg_of_add_eq_zero_right h]
    exact J.neg_mem (J.sum_mem fun j _ => J.mul_mem_right _ (ex j))
  have ey j : H4.Tower.Plane.y (fun _ => 1) (m a) (b a) x j ∈ J := by
    apply J.sub_mem (J.sum_mem fun l _ => J.mul_mem_right _ (ex l))
    rw [Fin.sum_univ_one]
    exact J.mul_mem_left _ ez
  obtain ⟨j,hj⟩ := nz (fun j => (mem_maximalIdeal _).mp (by
    have t := J.add_mem (em j) (J.sub_mem (ey j)
      (J.mul_mem_left (2*m a j 0) (show short a w x ∈ J from J.sub_mem ew ez)))
    rwa [long,sub_add_cancel] at t))
  exact hn j hj

theorem map_short (f : R →+* S) :
    f (short a w x) = short (f ∘ a) (f w) (f ∘ x) := by
  simp [short,H4.Tower.Plane.z,m,map_sum]

theorem map_long (f : R →+* S) (j : Ix) :
    f (long a w x v j) = long (f ∘ a) (f w) (f ∘ x) (f ∘ v) j := by
  simp [long,H4.Tower.Plane.y,H4.Tower.Plane.z,m,b,map_sum,map_short,map_ofNat]

theorem scale_z (c : R) (l : Fin 1) :
    H4.Tower.Plane.z (m a) (fun j => c*x j) l = c * H4.Tower.Plane.z (m a) x l := by
  simp only [H4.Tower.Plane.z,Finset.mul_sum,mul_assoc]

theorem scale_short (c : R) :
    short a (c*w) (fun j => c*x j) = c * short a w x := by
  rw [short,scale_z,short,mul_sub]

theorem scale_long (c : R) (j : Ix) :
    long a (c*w) (fun j => c*x j) (fun j => c*v j) j = c * long a w x v j := by
  simp only [long,H4.Tower.Plane.y,Fin.sum_univ_one,scale_z,scale_short,
    mul_sub,Finset.mul_sum,mul_assoc]
  ring

theorem zero_iff :
    (short a w x = 0 ∧ ∀ j, long a w x v j = 0) ↔
      (H4.Tower.Plane.z (m a) x = (fun _ => w) ∧
       H4.Tower.Plane.y (fun _ => 1) (m a) (b a) x = v) := by
  constructor
  · rintro ⟨h,k⟩
    constructor
    · funext j
      rw [Subsingleton.elim j 0]
      exact (sub_eq_zero.mp h).symm
    funext j
    exact (sub_eq_zero.mp (by simpa only [long,h,mul_zero,sub_zero] using k j)).symm
  rintro ⟨h,k⟩
  have e : short a w x = 0 := sub_eq_zero.mpr (congrFun h 0).symm
  exact ⟨e,fun j => by rw [long,e,mul_zero,sub_zero,k,sub_self]⟩
end Shift

#print axioms Shift.quad
#print axioms Shift.nonzero
#print axioms Shift.map_long
#print axioms Shift.zero_iff
end H4.Stacks433.Plane
end
