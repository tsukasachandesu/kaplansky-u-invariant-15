import WeakFrame
import ExactDrop

/-!
# The component homomorphism in the nine against ten drop
-/

namespace Kap15.Nine
open Index CliffordAlgebra QuadraticMap

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

def letters {k : ℕ} (g : Fin k → A) : (Fin k → K) →ₗ[K] A where
  toFun t := ∑ i, t i • g i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_smul, Finset.smul_sum]

theorem letters_square {k : ℕ} {g : Fin k → A} {w : Fin k → K}
    (hs : ∀ i, g i * g i = algebraMap K A (w i))
    (ha : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (x : Fin k → K) :
    letters g x * letters g x = algebraMap K A (Diag w x) := by
  change (∑ i, x i • g i) * (∑ i, x i • g i) = _
  rw [Drop.sum_sq_of_anticomm]
  · simp only [Diag, weightedSumSquares_apply, smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_smul_comm, hs, Algebra.smul_def, ← map_mul, mul_comm]
  · intro i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ha i j hij, smul_neg, mul_comm (x i)]

theorem onto_of_frame [NeZero (2 : K)] [Nontrivial A] [Module.Finite K A]
    {n : ℕ} (he : n % 2 = 0) (hd : Module.finrank K A = 2 ^ n)
    {w : Fin (n+1) → K} (hw : ∀ i, w i ≠ 0) (hf : Frame (A := A) w) :
    ∃ f : CliffordAlgebra (Diag w) →ₐ[K] A, Function.Surjective f := by
  obtain ⟨g, hs, ha⟩ := hf
  let f : CliffordAlgebra (Diag w) →ₐ[K] A :=
    CliffordAlgebra.lift _ ⟨letters g, letters_square hs ha⟩
  have mem : ∀ i, g i ∈ f.range := by
    intro i
    refine ⟨ι (Diag w) (Pi.single i 1), ?_⟩
    change (CliffordAlgebra.lift _ _) (ι (Diag w) _) = _
    rw [CliffordAlgebra.lift_ι_apply]
    change (∑ j, (Pi.single i 1 : Fin (n+1) → K) j • g j) = g i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  exact ⟨f, full_subalgebra he hd hw hs ha f.range mem⟩

def lastSwitch {k : ℕ} : ((Fin (k+1) → K) × K) ≃ₗ[K] (Fin (k+2) → K) where
  toFun t := Fin.snoc (α := fun _ => K)
    (Fin.snoc (α := fun _ => K) (fun i : Fin k => t.1 i.succ) t.2) (t.1 0)
  invFun z := (Fin.cons (z (Fin.last (k+1))) (fun i : Fin k => z i.castSucc.castSucc),
    z (Fin.castSucc (Fin.last k)))
  left_inv t := by
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · simp
  right_inv z := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  map_smul' a x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

def switchIso {b : Fin 10 → K} (hb : ∀ i, b i ≠ 0) :
    (EquivEven.Q' (Diag (weights b))).IsometryEquiv
      ((-(b (Fin.castSucc (Fin.last 8)))⁻¹) • Diag b) := by
  refine ⟨lastSwitch (k := 8), ?_⟩
  intro t
  rw [EquivEven.Q'_apply]
  simp only [Diag, weightedSumSquares_apply, smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ (n := 8), Fin.sum_univ_castSucc (n := 9), Fin.sum_univ_castSucc (n := 8)]
  simp only [lastSwitch, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc,
    Fin.snoc_last, weights, Fin.cons_zero, Fin.cons_succ]
  let d := b (Fin.castSucc (Fin.last 8))
  have hd : d ≠ 0 := hb _
  have hsum : (∑ i : Fin 8, -d⁻¹ * b i.castSucc.castSucc *
      (t.1 i.succ * t.1 i.succ)) = -d⁻¹ *
      ∑ i : Fin 8, b i.castSucc.castSucc * (t.1 i.succ * t.1 i.succ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [hsum]
  dsimp only [d] at hd ⊢
  field_simp
  <;> ring

theorem component [Invertible (2 : K)] [NeZero (2 : K)]
    {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0)
    {b : Fin 10 → K} (hb : ∀ i, b i ≠ 0)
    (hf : Frame (A := OddEven (n := 4) a) (weights b)) :
    ∃ f : even (Diag b) →ₐ[K] OddEven (n := 4) a, Function.Surjective f := by
  obtain ⟨hfin, hr, _⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  have : Nontrivial (OddEven (n := 4) a) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hr]; decide)
  obtain ⟨f, hsurj⟩ := onto_of_frame (n := 8) (by decide) hr (weights_ne hb) hf
  let e := removeLine (neg_ne_zero.mpr (inv_ne_zero (hb _))) (switchIso hb)
  exact ⟨f.comp e.toAlgHom, hsurj.comp e.surjective⟩

end Kap15.Nine
