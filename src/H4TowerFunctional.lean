import H4TowerCross

/-! # 有限自由加群の非零部分加群から原始イデアルへの写像

座標を一つ選び、共通因子を除いた写像の核を取る。
核に向かう cross の像ではその座標が消え、cross 自身の核は自由。
-/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsDomain R]
variable [UniqueFactorizationMonoid R] [IsNoetherianRing R] [Algebra ℚ R]
variable {I : Type} {M : Submodule R (I → R)}

theorem primitive_projection (s : Finset I) (nz : M ≠ ⊥)
    (supp : ∀ x ∈ M, ∀ i, i ∉ s → x i = 0) :
    ∃ r : M →ₗ[R] R, Primitive r.range ∧ Free R r.ker := by
  classical
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    obtain ⟨i,ni⟩ := Function.ne_iff.mp nx
    have hi : i ∈ s := Classical.byContradiction fun h => ni (supp x hx i h)
    let f : M →ₗ[R] R := (LinearMap.proj i).comp M.subtype
    obtain ⟨p,hp,ker⟩ := primitive_part f (z:=⟨x,hx⟩) ni
    by_cases h : p.ker = ⊥
    · exact ⟨p,hp,by rw [h]; exact Free.of_subsingleton _ _⟩
    obtain ⟨z,hz,nz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have nzv : z.val ≠ 0 := fun e => nz' (Subtype.ext e)
    obtain ⟨j,nj⟩ := Function.ne_iff.mp nzv
    let r : p.ker →ₗ[R] R := ((LinearMap.proj j).comp M.subtype).comp p.ker.subtype
    have hr : r.range ≠ ⊥ := r.range.ne_bot_iff.mpr ⟨_,⟨⟨z,hz⟩,rfl⟩,nj⟩
    obtain ⟨v,hv,hfree⟩ := cross_choice r hp hr
    let incl : p.ker →ₗ[R] (I → R) := M.subtype.comp p.ker.subtype
    let d := incl.comp (cross p v)
    have inj : Function.Injective incl := M.subtype_injective.comp p.ker.subtype_injective
    have hn : d.range ≠ ⊥ := by
      apply d.range.ne_bot_iff.mpr
      refine ⟨d z,⟨z,rfl⟩,?_⟩
      rw [show d z = incl (cross p v (⟨z,hz⟩ : p.ker)) from rfl,cross_ker]
      intro he
      have he' := inj (he.trans (map_zero incl).symm)
      exact nz' (congrArg Subtype.val ((smul_right_injective p.ker hv)
        (he'.trans (smul_zero _).symm)))
    have hs : ∀ y ∈ d.range, ∀ j, j ∉ s.erase i → y j = 0 := by
      rintro _ ⟨a,rfl⟩ j hj
      let t := cross p v a
      by_cases e : j = i
      · subst j
        exact LinearMap.mem_ker.mp (ker t.property)
      · exact supp _ t.val.property j (fun he => hj (Finset.mem_erase.mpr ⟨e,he⟩))
    obtain ⟨u,hu,hfu⟩ := ih _ (Finset.erase_ssubset hi) hn hs
    have hf : Free R d.rangeRestrict.ker := by
      have eq : d.ker = (cross p v).ker := by
        ext y
        rw [LinearMap.mem_ker,LinearMap.mem_ker]
        exact ⟨fun e => inj (e.trans (map_zero incl).symm),fun e =>
          show incl (cross p v y) = 0 by rw [e,map_zero]⟩
      rw [LinearMap.ker_rangeRestrict,eq]
      exact hfree
    exact ⟨u.comp d.rangeRestrict,by rw [LinearMap.range_comp_of_range_eq_top u
      (LinearMap.range_rangeRestrict d)]; exact hu,
      free_kernel_comp d.rangeRestrict (LinearMap.range_eq_top.mp d.range_rangeRestrict) u⟩

theorem primitive_functional [Fintype I] (nz : M ≠ ⊥) :
    ∃ r : M →ₗ[R] R, Primitive r.range ∧ Free R r.ker :=
  primitive_projection Finset.univ nz (fun _ _ i h => (h (Finset.mem_univ i)).elim)

#print axioms primitive_functional
end H4.Tower
end
