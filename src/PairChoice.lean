import PairDetect
import GeneralCut

/-! Choosing a regular pair while retaining enough parameters perpendicular to it. -/
namespace Kap15.Hilbert
open Filter Module Submodule
open scoped Pointwise
variable {F L R S : Type} [Field F] [CharZero F] [Field L] [Algebra F L]
    [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    [AddCommGroup S] [Module F S]
    {B : R →ₗ[F] R →ₗ[F] F} {g : R →ₗ[F] L}
    {V : Submodule F L}

theorem general_surj (p : R →ₗ[F] S) (h : Function.Surjective p) :
    Tendsto p (general F R) (general F S) := by
  rintro u ⟨t,⟨y,hy⟩,ho,hu⟩
  obtain ⟨x,rfl⟩ := h y
  change p ⁻¹' u ∈ general F R
  refine ⟨p ⁻¹' t,⟨x,hy⟩,?_,Set.preimage_mono hu⟩
  intro r hr z
  filter_upwards [ho (p r) hr (p z)] with a ha
  simpa only [Set.mem_preimage,map_add,map_smul] using ha

theorem projection {v : R} (hv : B v v ≠ 0) :
    ∃ p : R →ₗ[F] (B v).ker, Function.Surjective p ∧
      ∀ w, (p w).val = w - (B v w / B v v) • v := by
  let f : R →ₗ[F] R := {
    toFun := fun w => w - (B v w / B v v) • v
    map_add' := by intro x y; rw [map_add,add_div,add_smul]; abel
    map_smul' := by
      intro a x
      rw [map_smul,smul_eq_mul,mul_div_assoc,RingHom.id_apply,smul_sub,smul_smul] }
  have he (w : R) : f w ∈ (B v).ker := by
    change B v (w - (B v w / B v v) • v) = 0
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv, sub_self]
  refine ⟨f.codRestrict _ he,?_,fun _ => rfl⟩
  intro w
  refine ⟨w.val,Subtype.ext ?_⟩
  change w.val - (B v w.val / B v v) • v = w.val
  rw [show B v w.val = 0 from w.property,zero_div,zero_smul,sub_zero]

theorem pair_choice {good : R → R → Prop}
    (hr : 5 ≤ finrank F R) (hs : ∀ v w, B v w = B w v)
    (hn : ∀ v, (∀ w, B v w = 0) → v = 0)
    (hv : V.FG) (hg : TailDeg 3 (growth V))
    (h : Reduction V g.range) (hle : g.range ≤ V)
    (hp : ∀ᶠ v in general F R, ∀ᶠ w in general F R, good v w) :
    ∃ v w, good v w ∧ ∃ (S : Type) (_ : AddCommGroup S) (_ : Module F S)
      (_ : FiniteDimensional F S) (j : S →ₗ[F] R), finrank F R ≤ finrank F S + 2 ∧
      (∀ r, B v (j r) = 0) ∧ (∀ r, B w (j r) = 0) ∧
      (∀ r, (∀ t, B (j r) (j t) = 0) → r = 0) ∧ Reduction V (g.comp j).range := by
  obtain ⟨v,hv₀,hrv,hpv⟩ := ((nonisotropic_generic (by omega) hs hn).and
    ((general_cut hv hg (by omega) g h hle B hn).and hp)).exists
  let A := LinearMap.ker (B v)
  let T := LinearMap.BilinForm.restrict B A
  have ht : ∀ u z, T u z = T z u := fun u z => hs _ _
  have htn : ∀ u, (∀ z, T u z = 0) → u = 0 := perpendicular_nondeg hs hn hv₀
  have hA : finrank F R ≤ finrank F A + 1 := perpendicular_rank B v
  obtain ⟨p,hsur,hp'⟩ := projection hv₀
  have hle' : (g.comp A.subtype).range ≤ V := by
    rintro _ ⟨u,rfl⟩
    exact hle ⟨u.val,rfl⟩
  obtain ⟨w,hvw,hw₀,hrw⟩ := (hpv.and ((general_surj p hsur).eventually
    ((nonisotropic_generic (show 0 < finrank F A by omega) ht htn).and
    (general_cut hv hg (show 4 ≤ finrank F A by omega) _ hrv hle' T htn)))).exists
  let S := LinearMap.ker (T (p w))
  have hS : finrank F A ≤ finrank F S + 1 := perpendicular_rank T (p w)
  refine ⟨v,w,hvw,S,inferInstance,inferInstance,inferInstance,A.subtype.comp S.subtype,
    by omega,fun r => r.val.property,?_,perpendicular_nondeg ht htn hw₀,hrw⟩
  intro r
  have he : B (p w).val r.val.val = 0 := r.property
  rw [hp' w,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    show B v r.val.val = 0 from r.val.property,smul_zero,sub_zero] at he
  exact he

end Kap15.Hilbert
