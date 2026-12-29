import DifferentialRank
import Paired
import RightIdeal

/-!
The two maps attached to an even form make a two-periodic complex.
The individual images carry the left action, even when the algebra has
index 64 instead of 128. No algebraic condition on the growth is needed here.
-/

namespace Kap15.Hilbert
open Module Index
open scoped TensorProduct Pointwise
variable {F L W : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup W] [Module F W] {n : ℕ}
  {a : Fin n → F} {c : F} {p q : Fin n → End F W}

theorem paired_bc_anti (L : Type) [Field L] [Algebra F L]
    (ht : ∀ i j, i ≠ j → p i * q j + p j * q i = 0) (i j : Fin n) (hij : i ≠ j) :
    (p i).baseChange L * (q j).baseChange L + (p j).baseChange L * (q i).baseChange L = 0 := by
  rw [← LinearMap.baseChange_mul,← LinearMap.baseChange_mul,← LinearMap.baseChange_add,
    ht i j hij, LinearMap.baseChange_zero]

theorem paired_diff_zero
    (hs : ∀ i, p i * q i = algebraMap F (End F W) (c*a i))
    (ht : ∀ i j, i ≠ j → p i * q j + p j * q i = 0)
    (x : Fin n → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) :
    differential p x * differential q x = 0 := by
  let f := algebraMap F L
  let j := algebraMap L (End L (L ⊗[F] W))
  unfold differential
  rw [paired_sum (D := End L (L ⊗[F] W)) (fun i => x i • (p i).baseChange L)
    (fun i => x i • (q i).baseChange L) _ Finset.univ]
  · calc
      _ = j (f c * (∑ i, f (a i) * x i^2)) := by
        rw [Finset.mul_sum,map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_mul_smul_comm,← LinearMap.baseChange_mul,hs,bc_scalar,
          Algebra.smul_def,← map_mul,map_mul (algebraMap F L)]
        change j (x i*x i*(f c * f (a i))) = _
        congr 1
        ring
      _ = 0 := by rw [show (∑ i, f (a i)*x i^2) = 0 from h,mul_zero,map_zero]
  · intro i j hij
    rw [smul_mul_smul_comm,smul_mul_smul_comm,mul_comm (x j),← smul_add,
      paired_bc_anti L ht i j hij,smul_zero]

theorem paired_diff_anti
    (hs : ∀ i, p i * q i = algebraMap F (End F W) (c*a i))
    (ht : ∀ i j, i ≠ j → p i * q j + p j * q i = 0)
    (x : Fin n → L) (i : Fin n) :
    differential p x * (q i).baseChange L + (p i).baseChange L * differential q x =
      x i • (algebraMap F (End F W) (2*(c*a i))).baseChange L := by
  unfold differential
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_eq_single i]
  · rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,← smul_add,
      ← LinearMap.baseChange_mul,← LinearMap.baseChange_add,hs,← map_add,two_mul]
  · intro j _ hji
    rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,← smul_add,paired_bc_anti L ht j i hji,smul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem paired_diff_image
    (hs : ∀ i, p i * q i = algebraMap F (End F W) (c*a i))
    (ht : ∀ i j, i ≠ j → p i * q j + p j * q i = 0)
    (x : Fin n → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) (U : Submodule F L) :
    (layer W U).map ((differential q x).restrictScalars F) ≤
      layer W (Submodule.span F (Set.range x) * U) ⊓ LinearMap.ker ((differential p x).restrictScalars F) := by
  rintro _ ⟨z,hz,rfl⟩
  constructor
  · change differential q x z ∈ _
    rw [layer_action,differential,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem_smul (Submodule.subset_span ⟨i,rfl⟩) (layer_baseChange hz (q i))
  · change (differential p x * differential q x) z = 0
    rw [paired_diff_zero hs ht x h]
    rfl

theorem paired_diff_kernel [NeZero (2 : F)] (hc : c ≠ 0) (ha : ∀ i, a i ≠ 0)
    (hs : ∀ i, p i * q i = algebraMap F (End F W) (c*a i))
    (ht : ∀ i j, i ≠ j → p i * q j + p j * q i = 0)
    (x : Fin n → L) (U : Submodule F L) :
    Submodule.span F (Set.range x) •
      (layer W U ⊓ LinearMap.ker ((differential q x).restrictScalars F)) ≤
      (layer W U).map ((differential p x).restrictScalars F) := by
  let d := differential p x
  let N := (layer W U).map (d.restrictScalars F)
  apply Submodule.smul_le.mpr
  intro r hr w hw
  have hw₀ : differential q x w = 0 := hw.2
  have hon (i : Fin n) : x i • w ∈ N := by
    let s : F := 2*(c*a i)
    have h₀ : s ≠ 0 := mul_ne_zero (NeZero.ne _) (mul_ne_zero hc (ha i))
    have he := DFunLike.congr_fun (paired_diff_anti hs ht x i) w
    change d ((q i).baseChange L w) + (p i).baseChange L (differential q x w) =
      x i • ((algebraMap F (End F W) s).baseChange L w) at he
    rw [hw₀,map_zero,add_zero,bc_scalar] at he
    change d ((q i).baseChange L w) = x i • (algebraMap F L s • w) at he
    rw [algebraMap_smul,smul_comm] at he
    refine ⟨s⁻¹ • (q i).baseChange L w,(layer W U).smul_mem _ (layer_baseChange hw.1 _),?_⟩
    rw [map_smul]
    change s⁻¹ • d ((q i).baseChange L w) = _
    rw [he,inv_smul_smul₀ h₀]
  refine Submodule.span_induction (p := fun r _ => r • w ∈ N) ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨i,rfl⟩
    exact hon i
  · rw [zero_smul]; exact N.zero_mem
  · intro x y _ _ hx hy
    rw [add_smul]; exact N.add_mem hx hy
  · intro a x _ hx
    rw [smul_assoc]
    exact N.smul_mem _ hx

variable {D : Type} [Ring D] [Algebra F D] [Nontrivial D] [FiniteDimensional F W]

theorem differential_index_six (hi : IndexBound F 6 D) (hd : finrank F D = 16384)
    (ρ : D →ₐ[F] End F W) (hr : ∀ r i, ρ r * p i = p i * ρ r)
    (x : Fin n → L) (U : Submodule F L) (hu : U.FG) :
    8192 ∣ finrank F ((layer W U).map ((differential p x).restrictScalars F)) := by
  let d := differential p x
  let N := (layer W U).map (d.restrictScalars F)
  have hs (r : D) : ∀ v ∈ N, extended_action L ρ r v ∈ N := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨(ρ r).baseChange L w,layer_baseChange hw _,?_⟩
    exact DFunLike.congr_fun (differential_central ρ hr x r).symm w
  have : Module.Finite F N := Module.Finite.iff_fg.mpr ((layer_fg W U hu).map _)
  exact index_six_rank (V := ↥N) hi hd (ActionRank.restrict (extended_action L ρ) N hs)

end Kap15.Hilbert
