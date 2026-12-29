import H4CorrectedReduction
import H4CorrectedTransfer

/-!
# 通常の Chow 群の全射性と補正 Chow 群の式 (8)

一般ファイバーでも旗の体でも同じ構成を使う。還元の核を使うのは次数 2 のみ。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky
namespace H4.LM.Corrected
universe u

variable {k K : Type} [Field k] [Field K] {P V : Scheme.{0}}
  {p : P ⟶ Spec (.of k)} {q : V ⟶ Spec (.of K)} [IsIntegral P] [IsIntegral V]
  {A B E L : Type u}
  [AddCommGroup A] [Module (ZMod 8) A] [AddCommGroup B] [Module (ZMod 8) B]
  {C : Corrected p A} {D : Corrected q B}

def Reduction.two (R : Reduction C) (x : C.M 2) : chow P 2 :=
  ⟨R.red x, R.red_mem 2 x.property⟩

/-- 分裂後の三係数は周囲の加法群から読み取る。 -/
structure Readout (D : Corrected q B) (target : D.M 2 → Coeff) (tail : D.M 5 → Coeff) where
  read : B →+ Triple
  two : ∀ w : D.M 2, read w = encode (target w)
  five : ∀ γ : D.M 5, read (D.v γ) = encode (shift (tail γ))

/-- 還元の両立を満たす制限から、既存の Layer を作る。
    型の同一視を後続の二次曲面の選び方から切り離すために e, l を使う。 -/
def Reduction.layer (R : Reduction C) (S : Reduction D)
    (r : Resolution p) {t : Resolution q} (h : D.Formula t 2)
    (e : E ≃ C.M 2) (l : L ≃ D.M 2)
    (res : chow P 2 → chow V 2) (onto : Function.Surjective res)
    (ext : E → L) (commute : ∀ x, S.two (l (ext x)) = res (R.two (e x)))
    (base : E → Coeff) (target : D.M 2 → Coeff) (tail : D.M 5 → Coeff)
    (stable : ∀ x, same (target (l (ext x))) (base x))
    (read : Readout D target tail) :
    Layer E L (D.M 5) (ULift.{u} (chow P 2)) (ULift.{u} (chow V 2)) base where
  red x := ⟨S.two (l x)⟩
  red₀ x := ⟨R.two (e x)⟩
  res x := ⟨res x.down⟩
  extend := ext
  surj y := by
    obtain ⟨x,hx⟩ := onto y.down
    exact ⟨⟨x⟩,congrArg ULift.up hx⟩
  lift y := by
    obtain ⟨z,hz⟩ := R.surjective r 2 y.down
    have he : R.two (e (e.symm z)) = y.down := by
      rw [e.apply_symm_apply]
      exact Subtype.ext hz
    exact ⟨e.symm z,congrArg ULift.up he⟩
  commute x := congrArg ULift.up (commute x)
  coord x := target (l x)
  tail := tail
  stable := stable
  fiber w y eq := by
    have he : S.red (l w) = S.red (l y) :=
      congrArg (fun z : ULift.{u} (chow V 2) => z.down.val) eq
    obtain ⟨γ,hγ⟩ := h.difference S (l w).property (l y).property he
    refine ⟨γ, encode_eq.mp ?_⟩
    rw [encode_plus, ← read.two, ← read.two, ← read.five, hγ, map_add]

/-- 初期生成の重みの消滅から、塔の seed に必要な二つの整数を取り出す。 -/
theorem Generators.seed {R : Reduction C} {r : Resolution p} {w : A →+ ZMod 8}
    (h₂ : C.Formula r 2) (h₅ : C.Formula r 5) (h₈ : C.Formula r 8)
    (g₂ : Generators R 2 w)
    (g₅ : Generators R 5 (w.comp C.v.toAddMonoidHom))
    (g₈ : Generators R 8 ((w.comp C.v.toAddMonoidHom).comp C.v.toAddMonoidHom))
    (coord : C.M 2 → Coeff)
    (hw : ∀ x : C.M 2, w x = (weight (coord x) : ZMod 8))
    (x : C.M 2) : ∃ a b, same (coord x) (generated a b) := by
  apply (Kaplansky.kernel _).mp
  have hz : (weight (coord x) : ZMod 8) = ((0 : ℤ) : ZMod 8) := by
    rw [← hw, Generators.initial_weight h₂ h₅ h₈ g₂ g₅ g₈, Int.cast_zero]
  rw [ZMod.intCast_eq_intCast_iff'] at hz
  simpa [H] using hz

#print axioms Generators.seed
#print axioms Reduction.layer
end H4.LM.Corrected
end
