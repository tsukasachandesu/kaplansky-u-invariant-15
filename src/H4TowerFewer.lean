import H4TowerCoordinate

/-! # 交代積から一つ少ない座標の表示へ

v における座標の単元性を使う。核が自由な r を選んだ場合、
v 方向を除いた表示の核は r の核と同型になる。
-/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsDomain R]
variable {G H : Type} [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]

theorem remove_direction (e : G ≃ₗ[R] R × H) (v : G) (hu : IsUnit (e v).1) :
    ∃ (b : G →ₗ[R] H) (d : H →ₗ[R] G), b v = 0 ∧ (∀ y, b (d y) = y) ∧
      ∀ x, ∃ t : R, d (b x) = x - t • v := by
  obtain ⟨u,hu⟩ := hu.exists_left_inv
  let χ := u • (LinearMap.fst R R H).comp e.toLinearMap
  let b := (LinearMap.snd R R H).comp e.toLinearMap - χ.smulRight (e v).2
  let d := e.symm.toLinearMap.comp (LinearMap.inr R R H)
  have ed (y : H) : e (d y) = (0,y) := e.apply_symm_apply (0,y)
  have hb (x : G) : b x = (e x).2 - (u * (e x).1) • (e v).2 := rfl
  refine ⟨b,d,?_,?_,?_⟩
  · rw [hb,hu,one_smul,sub_self]
  · intro y
    rw [hb,ed]
    simp
  · intro x
    refine ⟨u * (e x).1,e.injective ?_⟩
    rw [ed,map_sub,map_smul,hb]
    apply Prod.ext
    · change 0 = (e x).1 - (u * (e x).1) * (e v).1
      rw [mul_comm u,mul_assoc,hu,mul_one,sub_self]
    · rfl

variable [UniqueFactorizationMonoid R]
variable {p : G →ₗ[R] R} (r : p.ker →ₗ[R] R) {v w : G}

theorem present_mixed [Free R r.ker] (e : G ≃ₗ[R] R × H) (hu : IsUnit (e v).1)
    (hv : p v ≠ 0) (hb : IsRelPrime (p v) (mixed p r v w)) :
    ∃ q : H →ₗ[R] R, q.range = (mixed p r v).range ∧ Free R q.ker := by
  obtain ⟨b,d,bv,bd,db⟩ := remove_direction e v hu
  let q := (mixed p r v).comp d
  have qb (x : G) : q (b x) = mixed p r v x := by
    obtain ⟨t,ht⟩ := db x
    change mixed p r v (d (b x)) = _
    rw [ht,map_sub,map_smul,
      mixed_self,smul_zero,sub_zero]
  let i : r.ker →ₗ[R] H := (b.comp p.ker.subtype).comp r.ker.subtype
  have hi : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨t,ht⟩ := db x.val.val
    rw [show b x.val.val = 0 from hx,map_zero] at ht
    have eq := sub_eq_zero.mp ht.symm
    have hz := LinearMap.mem_ker.mp x.val.property
    rw [eq,map_smul,smul_eq_mul] at hz
    have nt := (mul_eq_zero.mp hz).resolve_right hv
    exact Subtype.ext (Subtype.ext (eq.trans (by rw [nt,zero_smul]; rfl)))
  have he : i.range = q.ker := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      change q (b x.val.val) = 0
      rw [qb,mixed_ker,LinearMap.mem_ker.mp x.property,mul_zero]
    · intro y hy
      obtain ⟨x,t,ht⟩ := mixed_zero_decompose r hv hb (x:=d y) (LinearMap.mem_ker.mp hy)
      refine ⟨x,?_⟩
      have h := bd y
      rw [ht,map_add,map_smul,bv,smul_zero,add_zero] at h
      exact h
  refine ⟨q,?_,Free.of_equiv ((LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ he))⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨d x,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨b x,qb x⟩

#print axioms present_mixed
end H4.Tower
end
