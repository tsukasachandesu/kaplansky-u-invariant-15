import H4Work06ToddFormula
import H4Work06ToddSegre

/-! # 射影束の整数係数の関係から補正作用 Operators を構成する -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open H4.LM (source_noetherian)
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {W : Source p} {l : Line W.Y} {ds : Pieces p W}

open H4.LM H4.LM.Truncated H4.LM.Corrected
open _root_.Kaplansky.Twist

open CategoryTheory.Limits
open H4.Generic (eta flatStalk)
set_option backward.isDefEq.respectTransparency.types false
variable (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]

open H4.Generic.Cycles.Frame (Op)
open H4.Generic.Cycles.Diagonal (quotientChern)

private theorem first_pow {X : Scheme.{0}} (b : AddMonoid.End (CH X 8))
    (n : ℕ) (z : Carrier X) : ((H b ^ n) z).1 = (b ^ n) z.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact congrArg b ih

variable [Infinite k] [IsLocallyNoetherian P] (D : ChernData p) (h : Line B.Y)

theorem bundle_t (i : ℕ) (z : Carrier P) :
    bundleOp B D h i (timesT z) = timesT (bundleOp B D h i z) := by
  change lift (properPush B.f (D.descend B) 8)
    ((H (c₁ B 8 h)^(5+i)) (tau (D.cap B) (lift (pullB B 8) (timesT z)))) = _
  rw [lift_t,tau_t,H_pow_t,lift_t]
  rfl

theorem bundle_head (i : ℕ) (x : CH P 0) :
    (bundleOp B D h i (constTerm P (reduce 8 x))).1 =
      reduce 8 (properPush B.f (D.descend B) 0 ((c₁ B 0 h^(5+i)) (pullB B 0 x))) := by
  have := source_noetherian p B
  have e (n : ℕ) (y : CH B.Y 0) :
      (c₁ B 8 h ^ n) (reduce 8 y) = reduce 8 ((c₁ B 0 h ^ n) y) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact (congrArg (c₁ B 8 h) ih).trans (T04.first_reduce B.qp (frames h) 8 _).symm
  have r : pullB B 8 (reduce 8 x) = reduce 8 (pullB B 0 x) := by
    obtain ⟨z,rfl⟩ := cl_surj _ x
    rfl
  let z := tau (D.cap B) (lift (pullB B 8) (constTerm P (reduce 8 x)))
  change properPush B.f (D.descend B) 8 (((H (c₁ B 8 h))^(5+i)) z).1 = _
  rw [first_pow,show z.1 = reduce 8 (pullB B 0 x) from r,e,properPush_reduce]

variable (U : Op P) (rel : ProjectiveRelation U (pullB B 0)
    (properPush B.f (D.descend B) 0) (c₁ B 0 h))

include rel in
theorem bundle_coefficients (i : ℕ) :
    multiply (quotientChern U i) (linear (bundleOp B D h i)) (quadratic (bundleOp B D h i)) =
      bundleOp B D h i := by
  apply coefficients _ _ (bundle_t B D h i)
  intro x
  obtain ⟨y,rfl⟩ := reduce_surjective 8 x
  rw [bundle_head,mod8End_reduce,segre _ _ _ _ rel]

variable [CharZero k] [IsIntegral P] [LocallyOfFiniteType p]

def operators (rel : ProjectiveRelation U (pullB B 0)
    (properPush B.f (D.descend B) 0) (c₁ B 0 h)) (chart : ChartFive B)
    (w : Whitney D) (norm : ∀ W : Source p, PrincipalNorm (square B W).f)
    (a : ∀ W, Relative B D W (norm W)) : Operators D.terms (quotientChern U) where
  linear i := linear (bundleOp B D h i)
  quadratic i := quadratic (bundleOp B D h i)
  on_gen i _ _ W _ _ := by
    rw [bundle_coefficients B D h U rel]
    exact on_gen B D W chart w (norm W) (a W) h i

#check @operators
#print axioms bundle_coefficients
#print axioms operators
end H4.Work.T06
end
