import Index

/-! # 一般値を含む二次拡大に沿った小さい斜体の保存

Kap15.Index.mvPoly_pencil_induction の斜体版を五変数切片の定数項に適用。
平方根があれば、斜体の中に六つの反交換する可逆元が生じる。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil
open Index Module
open scoped TensorProduct
set_option maxHeartbeats 600000

variable {F K : Type} [Field F] [Field K] {r : ℕ}

abbrev Rational (F : Type) [Field F] (r : ℕ) := FractionRing (MvPolynomial (Fin r) F)

def diagonalValue (c : F) (a : Fin r → F) : Rational F r :=
  algebraMap F (Rational F r) c + ∑ i, algebraMap F (Rational F r) (a i) *
    (algebraMap (MvPolynomial (Fin r) F) (Rational F r) (MvPolynomial.X i)) ^ 2

theorem diagonalValue_mul (s c : F) (a : Fin r → F) :
    algebraMap F (Rational F r) s * diagonalValue c a =
      diagonalValue (s*c) (fun i => s*a i) := by
  simp only [diagonalValue,mul_add,Finset.mul_sum,map_mul,mul_assoc]

def PreservesSmall (F : Type) [Field F] [Algebra F K] (z : K) : Prop :=
  ∀ (D : Type) [Ring D] [Nontrivial D] [Algebra F D] [FiniteDimensional F D]
    [NoZeroDivisors D], finrank F D ≤ 16 →
    NoZeroDivisors (K ⊗[F] D) ∧
      ∀ s : F, s ≠ 0 → ∀ x : K ⊗[F] D, x * x ≠ algebraMap K _ (algebraMap F K s * z)

theorem frame_size [NeZero (2 : F)] {D : Type} [Ring D] [Nontrivial D] [Algebra F D]
    [FiniteDimensional F D] {b : Fin r → F} (hb : ∀ i, b i ≠ 0)
    (h : Frame (A:=D) b) (hr : 6 ≤ r) : 64 ≤ finrank F D := by
  obtain ⟨g,hg,hn⟩ := h
  by_contra! lt
  let ι := Fin.castLE hr
  apply no_frame_below_pow (K:=F) (A:=D) (I:=Fin 6) (by decide)
    (by simpa using lt) (b ∘ ι) (fun i => hb _)
  refine ⟨g ∘ ι,?_,?_⟩
  · intro i
    rw [pow_two]
    exact hg _
  · intro i j hij
    exact hn _ _ (fun he => hij (Fin.ext (congrArg (@Fin.val r) he)))

theorem preserves_diagonal [NeZero (2 : F)] (hr : 5 ≤ r)
    {c : F} (hc : c ≠ 0) {b : Fin r → F} (hb : ∀ i, b i ≠ 0) :
    PreservesSmall F (diagonalValue c b) := by
  intro D _ _ _ _ _ hD
  refine ⟨(mvPoly_pencil_induction r F D c b).1,?_⟩
  intro s hs x hx
  rw [diagonalValue_mul] at hx
  have hf := (mvPoly_pencil_induction r F D (s*c) (fun i => s*b i)).2 x hx
  have ge := frame_size (fun i => ?_) hf (by omega)
  · omega
  · cases i using Fin.cases with
    | zero => exact mul_ne_zero hs hc
    | succ i => simpa using mul_ne_zero hs (hb i)

#print axioms frame_size
#print axioms preserves_diagonal
end Kap15.H4Coordinates.Cuts.Pencil
end
