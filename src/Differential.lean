import ExactDrop
import TensorStep

/-!
# The Clifford differential, without any smoothness assumptions

Extend the endomorphisms to L, form their linear combination with
the coordinates of the isotropic point, and use the anticommutator
to send each coordinate times the kernel back into the image.
-/

namespace Kap15.Hilbert
open Module
open scoped TensorProduct Pointwise
variable {F L W : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup W] [Module F W] {n : ℕ}
  {a : Fin n → F} {c : F} {g : Fin n → End F W}

noncomputable def differential (g : Fin n → End F W) (x : Fin n → L) :
    End L (L ⊗[F] W) := ∑ i, x i • (g i).baseChange L

theorem bc_scalar (L W : Type) [Field L] [Algebra F L] [AddCommGroup W] [Module F W]
    (s : F) : (algebraMap F (End F W) s).baseChange L =
    algebraMap L (End L (L ⊗[F] W)) (algebraMap F L s) := by
  rw [Algebra.algebraMap_eq_smul_one,LinearMap.baseChange_smul,LinearMap.baseChange_one,
    Algebra.algebraMap_eq_smul_one (R := L),algebraMap_smul]

theorem bc_anti (L : Type) [Field L] [Algebra F L]
    (ht : ∀ i j, i ≠ j → g i * g j + g j * g i = 0) (i j : Fin n) (hij : i ≠ j) :
    (g i).baseChange L * (g j).baseChange L + (g j).baseChange L * (g i).baseChange L = 0 := by
  rw [← LinearMap.baseChange_mul,← LinearMap.baseChange_mul,← LinearMap.baseChange_add,
    ht i j hij, LinearMap.baseChange_zero]

theorem differential_sq
    (hs : ∀ i, g i * g i = algebraMap F (End F W) (c*a i))
    (ht : ∀ i j, i ≠ j → g i * g j + g j * g i = 0)
    (x : Fin n → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) :
    differential g x * differential g x = 0 := by
  let f := algebraMap F L
  let j := algebraMap L (End L (L ⊗[F] W))
  unfold differential
  rw [Drop.sum_sq_of_anticomm (R := End L (L ⊗[F] W))
    (fun i => x i • (g i).baseChange L) _ Finset.univ]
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
    apply eq_neg_of_add_eq_zero_left
    rw [smul_mul_smul_comm,smul_mul_smul_comm,mul_comm (x j),← smul_add,
      bc_anti L ht i j hij,smul_zero]

theorem differential_anti
    (hs : ∀ i, g i * g i = algebraMap F (End F W) (c*a i))
    (ht : ∀ i j, i ≠ j → g i * g j + g j * g i = 0)
    (x : Fin n → L) (i : Fin n) :
    differential g x * (g i).baseChange L + (g i).baseChange L * differential g x =
      x i • (algebraMap F (End F W) (2*(c*a i))).baseChange L := by
  unfold differential
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_eq_single i]
  · rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,← smul_add,
      ← LinearMap.baseChange_mul,← LinearMap.baseChange_add,hs,← map_add,two_mul]
  · intro j _ hji
    rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,← smul_add,bc_anti L ht j i hji,smul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem differential_image
    (hs : ∀ i, g i * g i = algebraMap F (End F W) (c*a i))
    (ht : ∀ i j, i ≠ j → g i * g j + g j * g i = 0)
    (x : Fin n → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) (U : Submodule F L) :
    (layer W U).map ((differential g x).restrictScalars F) ≤
      layer W (Submodule.span F (Set.range x) * U) ⊓ LinearMap.ker ((differential g x).restrictScalars F) := by
  rintro _ ⟨z,hz,rfl⟩
  constructor
  · change differential g x z ∈ _
    rw [layer_action,differential,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem_smul (Submodule.subset_span ⟨i,rfl⟩) (layer_baseChange hz (g i))
  · change (differential g x * differential g x) z = 0
    rw [differential_sq hs ht x h]
    rfl

theorem differential_kernel [NeZero (2 : F)] (hc : c ≠ 0) (ha : ∀ i, a i ≠ 0)
    (hs : ∀ i, g i * g i = algebraMap F (End F W) (c*a i))
    (ht : ∀ i j, i ≠ j → g i * g j + g j * g i = 0)
    (x : Fin n → L) (U : Submodule F L) :
    Submodule.span F (Set.range x) •
      (layer W U ⊓ LinearMap.ker ((differential g x).restrictScalars F)) ≤
      (layer W U).map ((differential g x).restrictScalars F) := by
  let d := differential g x
  let N := (layer W U).map (d.restrictScalars F)
  apply Submodule.smul_le.mpr
  intro r hr w hw
  have hw₀ : d w = 0 := hw.2
  have hon (i : Fin n) : x i • w ∈ N := by
    let s : F := 2*(c*a i)
    have h₀ : s ≠ 0 := mul_ne_zero (NeZero.ne _) (mul_ne_zero hc (ha i))
    have he := DFunLike.congr_fun (differential_anti hs ht x i) w
    change d ((g i).baseChange L w) + (g i).baseChange L (d w) =
      x i • ((algebraMap F (End F W) s).baseChange L w) at he
    rw [hw₀,map_zero,add_zero,bc_scalar] at he
    change d ((g i).baseChange L w) = x i • (algebraMap F L s • w) at he
    rw [algebraMap_smul,smul_comm] at he
    refine ⟨s⁻¹ • (g i).baseChange L w,(layer W U).smul_mem _ (layer_baseChange hw.1 _),?_⟩
    rw [map_smul]
    change s⁻¹ • d ((g i).baseChange L w) = _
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

end Kap15.Hilbert
