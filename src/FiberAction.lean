import MixedRank
import PairedDifferential

/-! Divisibility for arbitrary modules, including images of the two differentials. -/
namespace Kap15
open Module Index
variable {K D V : Type} [Field K] [Ring D] [Algebra K D] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] {h : ℕ}

theorem IndexBound.action_power (hi : IndexBound K h D) (ρ : D →ₐ[K] End K V) :
    ∃ r : ℕ, finrank K D = 4^r ∧ 2^(h+r) ∣ finrank K V := by
  induction hi generalizing V with
  | @division A _ _ _ _ _ r hr dim =>
    refine ⟨r,dim,dvd_trans ?_ (ActionRank.division ρ)⟩
    rw [dim,show (4:ℕ)=2^2 by decide,← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  | @matrix A _ _ prev ih =>
    have := prev.finite
    rw [Module.finrank_matrix,Fintype.card_fin]
    rcases subsingleton_or_nontrivial V with ht|ht
    · obtain ⟨r,hr,_⟩ := ih (Algebra.lsmul K K A)
      exact ⟨r+1,by rw [hr,pow_succ];ring, by rw [Module.finrank_zero_of_subsingleton]; exact dvd_zero _⟩
    obtain ⟨U,_,_,_,_,τ,hd⟩ := Mixed.matrix_half ρ
    obtain ⟨r,hr,hv⟩ := ih τ
    refine ⟨r+1,by rw [hr,pow_succ];ring,?_⟩
    rw [←hd,←Nat.add_assoc,pow_succ']
    exact Nat.mul_dvd_mul_left 2 hv
  | equiv e _ ih =>
    rw [e.toLinearEquiv.finrank_eq]
    exact ih (ρ.comp e.symm.toAlgHom)

theorem IndexBound.action_dvd (hi : IndexBound K h D) {r : ℕ} (hd : finrank K D = 4^r)
    (ρ : D →ₐ[K] End K V) : 2^(h+r) ∣ finrank K V := by
  obtain ⟨m,hm,hv⟩ := hi.action_power ρ
  have he : r=m := Nat.pow_right_injective (by decide : 2 ≤ 4) (hd.symm.trans hm)
  exact he.symm ▸ hv

namespace Hilbert.Fiber
open scoped TensorProduct Pointwise
variable {F L W : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W] {n : ℕ}
  {p : Fin n → End F W} {A : Type} [Ring A] [Algebra F A]

theorem differential_divisibility {r : ℕ} (hi : IndexBound F h A) (hd : finrank F A = 4^r)
    (ρ : A →ₐ[F] End F W) (hr : ∀ a i, ρ a * p i = p i * ρ a)
    (x : Fin n → L) (U : Submodule F L) (hu : U.FG) :
    2^(h+r) ∣ finrank F ((layer W U).map ((differential p x).restrictScalars F)) := by
  let d := differential p x
  let N := (layer W U).map (d.restrictScalars F)
  have hs (a : A) : ∀ v ∈ N, extended_action L ρ a v ∈ N := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨(ρ a).baseChange L w,layer_baseChange hw _,?_⟩
    exact DFunLike.congr_fun (differential_central ρ hr x a).symm w
  have : Module.Finite F N := Module.Finite.iff_fg.mpr ((layer_fg W U hu).map _)
  exact hi.action_dvd hd (V := ↥N) (ActionRank.restrict (extended_action L ρ) N hs)

end Hilbert.Fiber
end Kap15
#print axioms Kap15.IndexBound.action_dvd
#print axioms Kap15.Hilbert.Fiber.differential_divisibility
