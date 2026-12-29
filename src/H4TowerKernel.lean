import H4TowerAvoid

/-! # 合成の核の分裂

OpenAI の SplitSurj.of_projective と LinSES.finrank_eq の分裂部分を移植。
次元を取る前の同型を残し、右端の核だけに自由性を要求する。
Apache-2.0, OpenAI, openai/math, Lean 4.33.1 向け変更
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BSD/AG/VB/Split.lean
-/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R]
variable {G H : Type} [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]

theorem split_kernel (d : G →ₗ[R] H) (hd : Function.Surjective d)
    (r : H →ₗ[R] R) [Module.Free R r.ker] :
    Nonempty ((r.comp d).ker ≃ₗ[R] d.ker × r.ker) := by
  let u : d.ker →ₗ[R] (r.comp d).ker := d.ker.subtype.codRestrict _ (fun x => by
    rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.subtype_apply,
      LinearMap.mem_ker.mp x.property,map_zero])
  let v : (r.comp d).ker →ₗ[R] r.ker :=
    (d.comp (r.comp d).ker.subtype).codRestrict _ (fun x => x.property)
  have hu : Function.Injective u := fun _ _ h => Subtype.ext (congrArg (fun x : (r.comp d).ker => x.val) h)
  have hv : Function.Surjective v := by
    intro y
    obtain ⟨x,e⟩ := hd y.val
    exact ⟨⟨x,by rw [LinearMap.mem_ker,LinearMap.comp_apply,e]; exact y.property⟩,Subtype.ext e⟩
  have he : Function.Exact u v := by
    intro y
    constructor
    · intro h
      exact ⟨⟨y.val,LinearMap.mem_ker.mpr (congrArg Subtype.val h)⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (LinearMap.mem_ker.mp x.property)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property v .id hv
  let e := (he.splitSurjectiveEquiv hu ⟨s, hs⟩).val
  exact ⟨e⟩

theorem free_kernel_comp (d : G →ₗ[R] H) (hd : Function.Surjective d)
    (r : H →ₗ[R] R) [Module.Free R r.ker] [Module.Free R d.ker] :
    Module.Free R (r.comp d).ker := by
  obtain ⟨e⟩ := split_kernel d hd r
  exact Module.Free.of_equiv e.symm

theorem free_kernel_retract {L : Type} [AddCommGroup L] [Module R L] [Module.Free R L]
    (e : G ≃ₗ[R] H × L) :
    Module.Free R (LinearMap.ker ((LinearMap.fst R H _).comp e.toLinearMap)) := by
  let w := (LinearMap.fst R H _).comp e.toLinearMap
  let i : L →ₗ[R] G := e.symm.toLinearMap.comp (LinearMap.inr R H _)
  have hi : Function.Injective i := e.symm.injective.comp (fun _ _ h => congrArg Prod.snd h)
  have he : i.range = w.ker := by
    ext x
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    change (∃ y, e.symm (0,y) = x) ↔ (e x).1 = 0
    constructor
    · rintro ⟨y,rfl⟩
      rw [e.apply_symm_apply]
    · exact fun h => ⟨(e x).2,by rw [← h,Prod.mk.eta,e.symm_apply_apply]⟩
  exact Module.Free.of_equiv ((LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ he))

#print axioms split_kernel
#print axioms free_kernel_comp
#print axioms free_kernel_retract
end H4.Tower
end
