import Differential
import ActionRank

/-!
# Divisibility of the images in the Clifford complex

Any finite-dimensional algebra acting on W and commuting with the
generators acts on each image over F. For a division algebra this
forces its dimension to divide the dimension of the image.
-/

namespace Kap15.Hilbert
open Module
open scoped TensorProduct Pointwise
variable {F L D W : Type} [Field F] [Field L] [Algebra F L] [Ring D] [Algebra F D]
  [AddCommGroup W] [Module F W] {n : ℕ} {k : ℕ}
  {a : Fin n → F} {c : F} {g : Fin n → End F W}

noncomputable def extended_action (L : Type) [Field L] [Algebra F L]
    (ρ : D →ₐ[F] End F W) : D →ₐ[F] End F (L ⊗[F] W) where
  toFun r := ((ρ r).baseChange L).restrictScalars F
  map_zero' := by rw [map_zero,LinearMap.baseChange_zero]; rfl
  map_one' := by rw [map_one,LinearMap.baseChange_one]; rfl
  map_mul' u v := by rw [map_mul,LinearMap.baseChange_mul]; rfl
  map_add' u v := by rw [map_add,LinearMap.baseChange_add]; rfl
  commutes' s := by
    rw [ρ.commutes,bc_scalar]
    apply LinearMap.ext
    intro v
    exact algebraMap_smul L s v

theorem differential_central (ρ : D →ₐ[F] End F W)
    (hr : ∀ r i, ρ r * g i = g i * ρ r) (x : Fin n → L) (r : D) :
    (ρ r).baseChange L * differential g x = differential g x * (ρ r).baseChange L := by
  unfold differential
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,← LinearMap.baseChange_mul,hr,
    LinearMap.baseChange_mul]

variable [FiniteDimensional F W] [FiniteDimensional F D] [Nontrivial D] [NoZeroDivisors D]

theorem differential_div (ρ : D →ₐ[F] End F W)
    (hr : ∀ r i, ρ r * g i = g i * ρ r) (x : Fin n → L)
    (U : Submodule F L) :
    finrank F D ∣ finrank F ((layer W U).map ((differential g x).restrictScalars F)) := by
  let d := differential g x
  let N := (layer W U).map (d.restrictScalars F)
  have hs (r : D) : ∀ v ∈ N, extended_action L ρ r v ∈ N := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨(ρ r).baseChange L w,layer_baseChange hw _,?_⟩
    exact DFunLike.congr_fun (differential_central ρ hr x r).symm w
  exact ActionRank.division (K := F) (D := D) (V := ↥N)
    (ActionRank.restrict (extended_action L ρ) N hs)

set_option maxHeartbeats 900000 in
theorem complex_of_generators [NeZero (2 : F)] (ha : ∀ i, a i ≠ 0) (hc : c ≠ 0)
    (hs : ∀ i, g i * g i = algebraMap F (End F W) (c*a i))
    (ht : ∀ i j, i ≠ j → g i * g j + g j * g i = 0)
    (ρ : D →ₐ[F] End F W) (hr : ∀ r i, ρ r * g i = g i * ρ r)
    (hd : finrank F D = 16384) (hw : finrank F W = 16384*k)
    (x : Fin n → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) :
    Nonempty (ComplexData k (Submodule.span F (Set.range x))) := by
  refine ⟨{ M := L ⊗[F] W
            T := layer W
            d := differential g x
            fg := layer_fg W
            rank := fun U hu => (layer_dim W U hu).trans (by rw [hw])
            action := layer_action W _
            div := ?_
            sub := differential_image hs ht x h
            sup := differential_kernel hc ha hs ht x }⟩
  intro U hu
  rw [← hd]
  exact differential_div ρ hr x U

end Kap15.Hilbert
