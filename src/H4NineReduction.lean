import H4AffinePencil
import H4ChowLine

/-!
# 9 変数への帰着

アフィン方程式の一変数をパラメータと見る。定数項が 0 になる
閉ファイバーも含めて一意分解性を使うので、体の拡大や
座標の消去のたびに等方性を仮定する必要がない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts
open QuadricCycle.Chart
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

namespace Pencil
variable {F : Type} [Field F] [CharZero F] {n : ℕ}

theorem fiber_factorial (p : F[X]) (b : Fin (n+5) → F) (hb : ∀ i, b i ≠ 0)
    (E : Type) [Field E] [Algebra F[X] E] :
    let A := Model p (Polynomial.C ∘ b)
    IsDomain (A ⊗[F[X]] E) ∧ UniqueFactorizationMonoid (A ⊗[F[X]] E) := by
  let σ := (algebraMap F[X] E).comp Polynomial.C
  let := σ.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let A := Model p (Polynomial.C ∘ b)
  let e := (Algebra.TensorProduct.comm F[X] A E).toRingEquiv.trans
    (change p (Polynomial.C ∘ b) E).toRingEquiv
  obtain ⟨hd,hf⟩ := factorial (algebraMap F[X] E p) (algebraMap F[X] E ∘ C ∘ b)
    (fun i => (map_ne_zero_iff σ σ.injective).mpr (hb i))
  exact ⟨e.injective.isDomain e,e.symm.toMulEquiv.uniqueFactorizationMonoid hf⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem reduce_one {r : ℤ} (c : F) (b : Fin (n+6) → F) (hb : ∀ i, b i ≠ 0)
    (hg : let ι := algebraMap F[X] (FractionRing F[X])
          AffineTwoZeroAt r (Spec (.of (Model (ι (C c + C (b 0) * X ^ 2))
            (ι ∘ C ∘ tail b))))) : AffineTwoZeroAt r (Spec (.of (Model c b))) := by
  let p := C c + C (b 0) * X ^ 2
  let d := C ∘ tail b
  let A := Model p d
  have := (factorial c b hb).1
  let e : Model c b ≃ₐ[F] A := split c b
  have : IsDomain A := e.symm.injective.isDomain e.symm
  have : Algebra.FiniteType F A := Algebra.FiniteType.trans (R := F) (S := F[X])
    (A := A) inferInstance inferInstance
  apply affineTwo_of_equiv e.toRingEquiv
  refine affineZero_line F A (fiber_factorial p (tail b) (fun i => hb i.succ)) ?_
  exact affineTwo_of_equiv ((Algebra.TensorProduct.comm F[X] A (FractionRing F[X])).toRingEquiv.trans
    (change p d (FractionRing F[X])).toRingEquiv) hg

#print axioms reduce_one

/-- Only the affine equation in eight unknowns is needed (nine homogeneous variables). -/
def NineAt (r : ℤ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (c : K), c ≠ 0 →
    ∀ (b : Fin 8 → K), (∀ i, b i ≠ 0) → AffineTwoZeroAt r (Spec (.of (Model c b)))

abbrev Nine := NineAt 0

theorem from_nine {r : ℤ} (h : NineAt r) (k : ℕ) (c : F) (hc : c ≠ 0) (b : Fin (k+8) → F)
    (hb : ∀ i, b i ≠ 0) : AffineTwoZeroAt r (Spec (.of (Model c b))) := by
  induction k generalizing F with
  | zero => exact h c hc b hb
  | succ k ih =>
    apply reduce_one (n := k+3) c b hb
    let E := FractionRing F[X]
    let ι := algebraMap F[X] E
    have hi : Function.Injective ι := IsFractionRing.injective F[X] E
    apply ih
    · exact (map_ne_zero_iff ι hi).mpr (fun e => hc (by
        simpa using congrArg Polynomial.constantCoeff e))
    · intro i
      exact (map_ne_zero_iff ι hi).mpr (C_ne_zero.mpr (hb i.succ))

theorem affineVanishing_iff_nine : AffineVanishing ↔ Nine := by
  constructor
  · intro h K _ _ c hc b hb
    let a := Fin.cons (α := fun _ => K) c b
    have ha : ∀ i, a i ≠ 0 := by
      intro i
      cases i using Fin.cases with
      | zero => simpa [a] using hc
      | succ i => simpa [a] using hb i
    have v := affineTwo_of_equiv (chartEquiv (n:=4) a).symm.toRingEquiv
      (h (m:=4) (by decide) a ha)
    rw [show tail a = b by ext i; simp [tail,a],show a 0 = c from Fin.cons_zero ..] at v
    exact v
  · intro h F _ _ m hm a ha
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ m by omega)
    apply affineTwo_of_equiv (chartEquiv a).toRingEquiv
    exact from_nine h k (a 0) (ha 0) (tail a) (fun i => ha i.succ)

theorem sectionGeneration_iff_nine : SectionGeneration ↔ Nine := by
  rw [← affineVanishing_iff_nine,← squareGeneration_iff_affine]
  exact ⟨fun h _ _ _ _ hr b hb _ _ g => (h hr b hb g).2,sectionGeneration_of_squares⟩

#print axioms sectionGeneration_iff_nine
end Pencil
end Kap15.H4Coordinates.Cuts
end
