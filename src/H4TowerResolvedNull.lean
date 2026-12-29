import H4TowerFreeNull
import H4TowerActualRing

/-! # 有限自由分解からの余次元二の消滅

部分加群から原始イデアルへの自由な核を持つ写像で帰納する。
次の自由加群からの表示では、核が一つ先の関係加群と自由加群の直和になる。
-/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsDomain R]
open Kap15.H4Coordinates.Cuts.Pencil.Cone
variable [UniqueFactorizationMonoid R] [IsNoetherianRing R] [Algebra ℚ R]
variable {N : Ideal R → Prop} {I : Type} {M : Submodule R (I → R)}

theorem NullLaws.of_split (laws : NullLaws N) [Fintype I]
    {p : (I → R) →ₗ[R] R} (hp : Primitive p.range)
    {H L : Type} [AddCommGroup H] [Module R H] [AddCommGroup L] [Module R L] [Free R L]
    (e : p.ker ≃ₗ[R] H × L) (s : H →ₗ[R] R) (hs : Primitive s.range)
    (hfs : Free R s.ker) (ns : N s.range) : N p.range := by
  let π : p.ker →ₗ[R] H := (LinearMap.fst R _ _).comp e.toLinearMap
  have hπ : Function.Surjective π := by
    intro x
    exact ⟨e.symm (x,0),by
      change (e (e.symm (x,0))).1 = x
      rw [e.apply_symm_apply]⟩
  have : Free R π.ker := free_kernel_retract (G:=p.ker) (L:=L) (H:=H) e
  have : Free R (s.comp π).ker := free_kernel_comp π hπ s
  have img : (s.comp π).range = s.range :=
    LinearMap.range_comp_of_range_eq_top s (LinearMap.range_eq_top.mpr hπ)
  apply laws.drop hp (s.comp π) (by rwa [img]) (by rwa [img])
  exact fun _ _ _ _ hq hfq => laws.free hq hfq

theorem NullLaws.resolved (laws : NullLaws N) (hm : Resolved M)
    (r : M →ₗ[R] R) (hr : Primitive r.range) (hf : Free R r.ker) : N r.range := by
  induction hm with
  | zero =>
    exact (hr.1 (LinearMap.range_eq_bot.mpr
      (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero,map_zero]))).elim
  | @step L J _ M d he tail ih =>
    subst M
    let p := r.comp d.rangeRestrict
    have eq : p.range = r.range :=
      LinearMap.range_comp_of_range_eq_top r (LinearMap.range_rangeRestrict d)
    have hp : Primitive p.range := eq.symm ▸ hr
    have onto := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict d)
    rw [←eq]
    by_cases hk : d.ker = ⊥
    · have : Free R d.rangeRestrict.ker := by
        rw [LinearMap.ker_rangeRestrict,hk]
        exact Free.of_subsingleton _ _
      exact laws.free hp (free_kernel_comp d.rangeRestrict onto r)
    obtain ⟨s,hs,hfs⟩ := primitive_functional hk
    have ns := ih s hs hfs
    obtain ⟨e⟩ := split_kernel d.rangeRestrict onto r
    let e' := e.trans ((LinearEquiv.ofEq _ _ d.ker_rangeRestrict).prodCongr
      (LinearEquiv.refl R r.ker))
    exact laws.of_split (p:=p) (H:=d.ker) (L:=r.ker) hp e' s hs hfs ns

theorem NullLaws.all (laws : NullLaws N) (res : AllResolved R) (I : Ideal R)
    (hi : Primitive I) : N I := by
  let M : Submodule R (Unit → R) := Submodule.comap (LinearMap.proj ()) I
  let r : M →ₗ[R] R := (LinearMap.proj ()).comp M.subtype
  have eq : r.range = I := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.property
    · intro x hx
      exact ⟨⟨fun _ => x,hx⟩,rfl⟩
  have hk : r.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact Subtype.ext (funext fun | () => hx)
  rw [← eq]
  apply laws.resolved (res Unit M) r (by rwa [eq])
  rw [hk]
  exact Free.of_subsingleton _ _

#print axioms NullLaws.resolved
#print axioms NullLaws.all
end H4.Tower
end
