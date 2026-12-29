import FourFlagWitt
import FullFrame

/-! Over a quadratic extension a half-dimensional isotropic subspace
projects onto the whole imaginary coordinate space for an anisotropic form. -/
noncomputable section
namespace Kap15.Subform
open Module QuadraticMap
variable {F : Type} [Field F] [NeZero (2:F)] {n k : ℕ} {d : F} {a : Fin n → F}

theorem quad_pair (z : Fin n → QuadraticAlgebra F d 0)
    (hz : Q (algebraMap F (QuadraticAlgebra F d 0) ∘ a) z = 0) :
    Q a (fun i => (z i).re) = -d * Q a (fun i => (z i).im) ∧
      B a (fun i => (z i).re) (fun i => (z i).im) = 0 := by
  have hr := congrArg (QuadraticAlgebra.reₗ d 0) hz
  have hi := congrArg (QuadraticAlgebra.imₗ d 0) hz
  simp only [Q,Function.comp_apply,map_sum,map_zero] at hr hi
  constructor
  · rw [neg_mul]
    apply eq_neg_of_add_eq_zero_left
    rw [Q,Q,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) hr
    intro i _
    change _ = (algebraMap F (QuadraticAlgebra F d 0) (a i) * z i ^ 2).re
    simp only [pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im]
    ring
  · refine (mul_eq_zero.mp (show (2:F) * B a _ _ = 0 from ?_)).resolve_left (NeZero.ne (2:F))
    rw [B,Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hi
    intro i _
    change _ = (algebraMap F (QuadraticAlgebra F d 0) (a i) * z i ^ 2).im
    simp only [pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im]
    ring

set_option maxHeartbeats 830000 in
theorem half_operator [Fact (∀ t : F, t^2 ≠ d + 0*t)] (ha : Aniso a)
    (hn : n ≤ 2*(k+1))
    (hh : ¬WittBound (Diag (algebraMap F (QuadraticAlgebra F d 0) ∘ a)) k)
    : ∃ g : (Fin n → F) →ₗ[F] (Fin n → F),
      ∀ v : Fin n → F, Q a (g v) = -d * Q a v ∧ B a (g v) v = 0 := by
  let L := QuadraticAlgebra F d 0
  unfold WittBound at hh
  push Not at hh
  obtain ⟨W,iW,jW,hW,f,hf,h0,hw⟩ := hh
  let : Module F W := Module.compHom W (algebraMap F L)
  have : IsScalarTower F L W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : FiniteDimensional F W := Module.Finite.trans L W
  let g : W →ₗ[F] (Fin n → F) := LinearMap.pi fun i =>
    (QuadraticAlgebra.imₗ d 0).comp
      ((LinearMap.proj i : (Fin n → L) →ₗ[L] L).comp f |>.restrictScalars F)
  have hq (w : W) : Q a (fun i => (f w i).re) = -d * Q a (g w) ∧
      B a (fun i => (f w i).re) (g w) = 0 := by
    apply quad_pair
    simpa only [Diag,weightedSumSquares_apply,smul_eq_mul,Q,pow_two] using h0 w
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have hz := (hq w).1
    rw [hw,show Q a 0 = 0 by simp [Q],mul_zero] at hz
    have h := ha _ hz
    apply hf
    rw [map_zero]
    funext i
    exact QuadraticAlgebra.ext (congrFun h i) (congrFun hw i)
  have htop : LinearMap.range g = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply Nat.le_antisymm (Submodule.finrank_le _)
    rw [LinearMap.finrank_range_of_inj hg,finrank_pi, Fintype.card_fin,
      ← finrank_mul_finrank F L W,QuadraticAlgebra.finrank_eq_two]
    change k < finrank L W at hw
    omega
  have he : finrank F W = finrank F (Fin n → F) := by
    rw [←LinearMap.finrank_range_of_inj hg,htop,finrank_top]
  let e := LinearEquiv.ofInjectiveOfFinrankEq g hg he
  let r : W →ₗ[F] (Fin n → F) := LinearMap.pi fun i =>
    (QuadraticAlgebra.reₗ d 0).comp
      ((LinearMap.proj i : (Fin n → L) →ₗ[L] L).comp f |>.restrictScalars F)
  refine ⟨r.comp e.symm.toLinearMap,fun v => ?_⟩
  have eq : g (e.symm v) = v := e.apply_symm_apply v
  have ht := hq (e.symm v)
  rw [eq] at ht
  exact ht

theorem half_quad [Fact (∀ t : F, t^2 ≠ d + 0*t)] (ha : Aniso a)
    (hn : n ≤ 2*(k+1))
    (hh : ¬WittBound (Diag (algebraMap F (QuadraticAlgebra F d 0) ∘ a)) k)
    (v : Fin n → F) :
    ∃ u : Fin n → F, Q a u = -d * Q a v ∧ B a u v = 0 := by
  obtain ⟨g,hg⟩ := half_operator ha hn hh
  exact ⟨g v,hg v⟩

end Kap15.Subform
end
#print axioms Kap15.Subform.half_quad
