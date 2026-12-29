import H4BCoefficients

/-! # B1　任意の 8 の約数で Stacks の作用と固有順像を直接計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Chow
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {P X : Scheme.{0}}

theorem residue_prime (m : ℤ) (h : m ∣ 8) (x : X) :
    residue m h (prime 8 x) = prime m x :=
  residue_mk m h (Finsupp.single x 1)

theorem residue_push (m : ℤ) (h : m ∣ 8) (f : X ⟶ P) [IsProper f]
    (desc : DivisorCriterion f) (z : CH X 8) :
    residue m h (properPush f desc 8 z) = properPush f desc m (residue m h z) := by
  obtain ⟨a,rfl⟩ := reduce_surjective 8 z
  rw [properPush_reduce,residue_reduce,residue_reduce,properPush_reduce]

theorem residue_act (m : ℤ) (h : m ∣ 8) (q : X ⟶ Spec (.of k))
    [LocallyOfFiniteType q] [QuasiCompact q] [CompactSpace X]
    (a : Series q) (i : ℕ) (z : CH X 8) :
    residue m h (act q 8 a i z) = act q m a i (residue m h z) := by
  obtain ⟨b,rfl⟩ := reduce_surjective 8 z
  rw [← act_reduce,residue_reduce,residue_reduce,act_reduce]

variable [CharZero k] [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]
    [QuasiCompact p] [CompactSpace P] (M : Models p)

/-- 同じ仮想接束を使い、法 m の基本類に直接作用させる。 -/
def ordinary (m : ℤ) (W : Source p) : CH P m × CH P m :=
  letI := source_noetherian p W
  let a := act (W.f ≫ₘ p) m (A4.virtualTangent M W)
  let z := prime m (genericPoint W.Y)
  let f := properPush W.f ((chernData M).descend W) m
  (f (Todd.t a z), f (Todd.t2 a z))

theorem residue_terms (m : ℤ) (h : m ∣ 8) (W : Source p) :
    let u := (chernData M).terms W
    (residue m h u.1,residue m h u.2) = ordinary M m W := by
  have := source_noetherian p W
  let q := W.f ≫ₘ p
  let a := A4.virtualTangent M W
  let z := prime 8 (genericPoint W.Y)
  let f := properPush W.f ((chernData M).descend W) 8
  have c := Todd.commute _ _ _ (residue_act m h q a) z
  change (residue m h (f (Todd.t (cap M projections W) z)),
    residue m h (f (Todd.t2 (cap M projections W) z))) = _
  rw [← A4.cap_act M (Cotangent.smooth_dimensions p M)]
  unfold f
  rw [residue_push,residue_push,c.1,c.2]
  unfold z
  rw [residue_prime]
  rfl

#print axioms residue_terms
end H4.Stacks433.B
end
