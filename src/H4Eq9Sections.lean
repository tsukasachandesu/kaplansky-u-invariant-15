import H4Eq9Polar
import H4A3Split

/-! # 式 (9)　双対系の射影と単元による正規化 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.LM H4.LM.Bertini H4.Stacks433.Homogeneous
open H4.Stacks433.EulerGeometry H4.Stacks433.A3
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {X Y : Scheme.{0}} {L M : Line X} {s t : Values X}

theorem units_open (h : L.IsSection s) : IsOpen {x : X | IsUnit (s x)} := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨U,hu,t,ht⟩ := h x
  refine ⟨X.basicOpen t,?_,(X.basicOpen t).isOpen,?_⟩
  · intro z hz
    have hz' := X.basicOpen_le t hz
    have a := (X.mem_basicOpen t z hz').mp hz
    rw [ht z hz'] at a
    exact isUnit_of_mul_isUnit_left a
  · apply (X.mem_basicOpen t x hu).mpr
    rw [ht x hu]
    exact (show IsUnit (s x) from hx).mul (Units.isUnit _)

theorem section_sub (hs : L.IsSection s) (ht : L.IsSection t) : L.IsSection (s-t) := by
  have g := Polar.sum_sections (a := fun i : Bool => if i then s else -t)
    (L := L) (by rintro (_ | _); exact Polar.negative ht; exact hs)
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false] at g
  rw [sub_eq_add_neg]
  exact g

theorem section_cancel (hs : L.IsSection s) (ht : (M.tensor (dual L)).IsSection t) :
    M.IsSection (s*t) := by
  intro x
  refine Eq.mp (congrArg (GermAt x) ?_) ((hs x).mul (ht x))
  funext z
  simp only [Line.tensor,dual,Pi.mul_apply,mul_inv,Units.val_mul,Pi.inv_apply,inv_inv]
  calc
    _ = (s z * t z * ↑(M.frame x z)⁻¹) * (↑(L.frame x z)⁻¹ * ↑(L.frame x z)) := by ring
    _ = _ := by rw [Units.inv_mul,mul_one]

theorem section_div (hs : L.IsSection s) (ht : (L.tensor M).IsSection t)
    (u : ∀ x, IsUnit (t x)) :
    (dual M).IsSection (fun x => s x * (↑(u x).unit⁻¹ : _)) := by
  intro x
  obtain ⟨U,hx,b,hb⟩ := ht x
  have ub : IsUnit b := by
    apply X.toRingedSpace.isUnit_of_isUnit_germ
    intro z hz
    rw [hb z hz]
    exact (u z).mul (Units.isUnit _)
  have v : GermAt x (fun z => ↑(u z).unit⁻¹ * (↑(L.frame x z) * ↑(M.frame x z))) := by
    refine ⟨U,hx,↑ub.unit⁻¹,fun z hz => ?_⟩
    apply (ub.map (X.presheaf.germ U z hz).hom).mul_right_cancel
    have key : ↑ub.unit⁻¹ * b = 1 := ub.unit.inv_mul
    rw [← map_mul,key,map_one,hb z hz]
    simp only [Line.tensor,Pi.mul_apply,mul_inv,Units.val_mul]
    symm
    calc
      _ = (↑(u z).unit⁻¹ * t z) * (↑(L.frame x z) * ↑(L.frame x z)⁻¹) *
          (↑(M.frame x z) * ↑(M.frame x z)⁻¹) := by ring
      _ = 1 := by rw [Units.mul_inv,Units.mul_inv,mul_one,mul_one]; exact (u z).unit.inv_mul
  refine Eq.mp (congrArg (GermAt x) ?_) ((hs x).mul v)
  funext z
  simp only [dual,Pi.inv_apply,inv_inv]
  calc
    _ = (s z * ↑(u z).unit⁻¹ * ↑(M.frame x z)) * (↑(L.frame x z)⁻¹ * ↑(L.frame x z)) := by ring
    _ = _ := by rw [Units.inv_mul,mul_one]

theorem pull_dual (g : Y ⟶ X) (L : Line X) : (dual L).pull g = dual (L.pull g) := by
  rfl

theorem pull_tensor (g : Y ⟶ X) (L M : Line X) :
    (L.tensor M).pull g = (L.pull g).tensor (M.pull g) := by
  simp [Line.pull,Line.tensor]
  rfl

#print axioms units_open
#print axioms section_sub
#print axioms section_cancel
#print axioms section_div
#print axioms pull_dual
#print axioms pull_tensor
end H4.Stacks433.Eq9
end
