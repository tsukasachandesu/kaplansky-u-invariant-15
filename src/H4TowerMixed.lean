import H4TowerPrimitive

/-! # 核への写像と、避けるべき素元が有限個であること -/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsDomain R]
variable {G : Type} [AddCommGroup G] [Module R G]

def cross (p : G →ₗ[R] R) (v : G) : G →ₗ[R] p.ker where
  toFun x := ⟨p v • x - p x • v, by
    rw [LinearMap.mem_ker,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      mul_comm,sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    change p v • (x+y) - p (x+y) • v = (p v • x - p x • v) + (p v • y - p y • v)
    rw [map_add,smul_add,add_smul]
    abel
  map_smul' a x := by
    apply Subtype.ext
    change p v • (a • x) - p (a • x) • v = a • (p v • x - p x • v)
    rw [smul_sub,smul_comm a,map_smul,smul_eq_mul,mul_smul]

def mixed (p : G →ₗ[R] R) (r : p.ker →ₗ[R] R) (v : G) : G →ₗ[R] R := r.comp (cross p v)

variable {p : G →ₗ[R] R} {r : p.ker →ₗ[R] R}

theorem cross_ker (p : G →ₗ[R] R) (v : G) (x : p.ker) :
    cross p v x = p v • x := by
  apply Subtype.ext
  change p v • x.val - p x.val • v = p v • x.val
  rw [LinearMap.mem_ker.mp x.property,zero_smul,sub_zero]

theorem mixed_ker (r : p.ker →ₗ[R] R) (v : G) (x : p.ker) :
    mixed p r v x = p v * r x := by
  rw [mixed,LinearMap.comp_apply,cross_ker,map_smul,smul_eq_mul]

@[simp] theorem mixed_self (r : p.ker →ₗ[R] R) (v : G) : mixed p r v v = 0 := by
  have h : cross p v v = 0 := Subtype.ext (sub_self _)
  rw [mixed,LinearMap.comp_apply,h,map_zero]

theorem mixed_line (r : p.ker →ₗ[R] R) (v w : G) (a : R) :
    mixed p r (v + a • w) w = mixed p r v w := by
  have e : cross p (v + a • w) w = cross p v w := by
    apply Subtype.ext
    change p (v + a • w) • w - p w • (v+a • w) = p v • w - p w • v
    rw [map_add,map_smul,add_smul,smul_add,smul_comm (p w) a,smul_eq_mul,mul_smul,
      add_sub_add_right_eq_sub]
  rw [mixed,mixed,LinearMap.comp_apply,e]
  rfl

theorem mixed_id (r : p.ker →ₗ[R] R) (v w x : G) :
    p x * mixed p r v w - p w * mixed p r v x = p v * mixed p r x w := by
  have e : p x • cross p v w - p w • cross p v x = p v • cross p x w := by
    apply Subtype.ext
    change p x • (p v • w - p w • v) - p w • (p v • x - p x • v) =
      p v • (p x • w - p w • x)
    rw [smul_sub,smul_sub,smul_sub,smul_comm (p v) (p x),
      smul_comm (p v) (p w),smul_comm (p x) (p w),sub_sub_sub_cancel_right]
  simpa only [map_sub,map_smul,smul_eq_mul,mixed,LinearMap.comp_apply] using congrArg r e

theorem mixed_dvd [UniqueFactorizationMonoid R] (r : p.ker →ₗ[R] R) {v w : G}
    (hp : IsRelPrime (p v) (mixed p r v w)) {x : G} (hd : p v ∣ mixed p r v x) :
    p v ∣ p x := by
  apply hp.dvd_of_dvd_mul_right
  have h : p v ∣ p x * mixed p r v w - p w * mixed p r v x := ⟨_,mixed_id r v w x⟩
  simpa using dvd_add h (dvd_mul_of_dvd_right hd (p w))

#print axioms mixed_id
#print axioms mixed_dvd
end H4.Tower
end
