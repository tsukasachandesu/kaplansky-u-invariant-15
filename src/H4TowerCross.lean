import H4TowerDivide

/-! # 核への写像の核は一つのベクトルで生成される -/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsDomain R]
variable {G : Type} [AddCommGroup G] [Module R G]
variable [UniqueFactorizationMonoid R]
variable {p : G →ₗ[R] R} (r : p.ker →ₗ[R] R) {v w : G}

theorem mixed_zero_decompose (hv : p v ≠ 0) (hb : IsRelPrime (p v) (mixed p r v w))
    {x : G} (hx : mixed p r v x = 0) :
    ∃ (y : r.ker) (t : R), x = y.val.val + t • v := by
  obtain ⟨t,ht⟩ := mixed_dvd r hb (x:=x) (hx.symm ▸ dvd_zero _)
  let z : p.ker := ⟨x - t • v,by
    rw [LinearMap.mem_ker,map_sub,map_smul,ht,smul_eq_mul,mul_comm,sub_self]⟩
  have hz : z ∈ r.ker := by
    rw [LinearMap.mem_ker]
    apply mul_left_cancel₀ hv
    rw [←mixed_ker r v,mul_zero]
    change mixed p r v (x-t • v) = 0
    rw [map_sub,hx,map_smul,mixed_self,smul_zero,sub_zero]
  exact ⟨⟨z,hz⟩,t,(sub_add_cancel x _).symm⟩

theorem cross_free [IsTorsionFree R G] (hv : p v ≠ 0)
    (hb : IsRelPrime (p v) (mixed p r v w)) : Free R (cross p v).ker := by
  let i := LinearMap.toSpanSingleton R G v
  have nv : v ≠ 0 := fun e => hv (by rw [e,map_zero])
  have hi : Function.Injective i := smul_left_injective R nv
  have he : i.range = (cross p v).ker := by
    apply le_antisymm
    · rintro _ ⟨t,rfl⟩
      rw [LinearMap.mem_ker,show i t = t • v from rfl,map_smul,
        show cross p v v = 0 from Subtype.ext (sub_self _),smul_zero]
    · intro x hx
      have hzero := LinearMap.mem_ker.mp hx
      obtain ⟨t,ht⟩ := mixed_dvd r hb (x:=x) (by
        rw [mixed,LinearMap.comp_apply,hzero,map_zero]; exact dvd_zero _)
      refine ⟨t,smul_right_injective G hv ?_⟩
      have e : p v • x = p x • v := sub_eq_zero.mp (congrArg Subtype.val hzero)
      change p v • (t • v) = p v • x
      rw [e,ht,mul_smul]
  exact Free.of_equiv ((LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ he))

theorem cross_choice [Algebra ℚ R] [IsTorsionFree R G]
    (hp : Primitive p.range) (hr : r.range ≠ ⊥) :
    ∃ v, p v ≠ 0 ∧ Free R (cross p v).ker := by
  letI := Module.compHom G (algebraMap ℚ R)
  let g : G →ₛₗ[algebraMap ℚ R] G := ⟨⟨id,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hg : Submodule.span R (Set.range g) = ⊤ := by
    change Submodule.span R (Set.range (@id G)) = ⊤
    rw [Set.range_id,Submodule.span_univ]
  obtain ⟨v,w,hv,_,hb,_⟩ := directions g hg hp r hr
  exact ⟨g v,hv,cross_free r hv hb⟩

#print axioms cross_choice
#print axioms mixed_zero_decompose
end H4.Tower
end
