import H4Work06ToddBase
import H4Work06ToddSegre

/-! # 五次元ファイバー上の低い冪の消滅

素サイクルを一般ファイバーの一般点へ移すと高さが五つ増える。
超平面で切るたびに高さが一つ減り、五回未満なら像の次元を上回る。
-/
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
variable [IsIntegral P] [LocallyOfFiniteType p] [IsLocallyNoetherian P]

theorem height_five (chart : ChartFive B) (x : P) :
    Order.height (Flag.liftPoint B.f x) = Order.height x + 5 := by
  have := source_noetherian p B
  have hd : (Order.height (genericPoint B.Y)).toNat =
      (Order.height (genericPoint P)).toNat + 5 := by
    obtain ⟨j,hj⟩ := chart P.functionField (eta P)
    have : Flat (eta P) := flatStalk P _
    rw [← affine_five P.functionField]
    refine generic_dimension p (B.f ≫ p) (j ≫ pullback.fst (eta P) B.f)
      (j ≫ pullback.snd (eta P) B.f) ?_
    simp only [Category.assoc,pullback.condition_assoc]
  have hf : Order.height (genericPoint P) ≠ ⊤ := by
    have h := (krullDim_trdeg p).1
    rw [← Order.height_top_eq_krullDim] at h
    change Order.height (⊤ : P) ≠ ⊤
    rw [WithBot.coe_injective h]
    simp
  have hc : Order.coheight x ≠ ⊤ := fun e => hf (by rw [← Low.height_add p x,e,add_top])
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hc
  have e := Low.lift_dim B.f (Flag.conditions_of_geometricallyReduced B.f)
      (Low.graded_of_finiteType (B.f ≫ p)) hn.symm
  have dim := congrArg (Nat.cast : ℕ → ℕ∞) hd
  rw [ENat.natCast_toNat B.finiteDim,Nat.cast_add,ENat.natCast_toNat hf] at dim
  apply WithTop.add_right_cancel hc
  rw [add_right_comm,Low.height_add p x,← hn,← e,Low.height_add (B.f ≫ p)]
  simpa using dim

variable [Infinite k] (a : DivisorCriterion B.f) (h : Line B.Y)

omit [IsIntegral P] [IsLocallyNoetherian P] in
theorem drop_power (j : ℕ) (x : B.Y) (lt : Order.height (B.f x) + j < Order.height x) :
    properPush B.f a 0 ((c₁ B 0 h ^ j) (prime 0 x)) = 0 := by
  have := source_noetherian p B
  induction j generalizing x with
  | zero =>
    have e : residueDegree B.f x = 0 :=
      not_ne_iff.mp fun ne => by
        rw [ResidueHeight.height_image p B.f x ne,Nat.cast_zero,add_zero] at lt
        exact lt.false
    change properPush B.f a 0 (prime 0 x) = _
    exact (properPush_single B.f a 0 x).trans (by rw [e,Nat.cast_zero]; exact zero_smul ℤ (prime 0 (B.f x)))
  | succ j ih =>
    rw [pow_succ]
    let f := (properPush B.f a 0).comp (c₁ B 0 h ^ j)
    change f (T04.first (frames h) 0 B.qp (prime 0 x)) = 0
    rw [T04.first_prime]
    apply Low.of_primes f.ker ((frames h).frameCycle x)
    intro y hy
    have cov : y ⋖ x := by_contra fun ne => hy ((frames h).frameAway ne)
    apply ih
    have le := Order.height_mono (show B.f y ≤ B.f x from cov.1.le.map B.f.continuous)
    by_contra! bad
    rw [Nat.cast_succ,← add_assoc,← height_step B x y cov] at lt
    exact lt.not_ge (add_le_add_left (bad.trans (add_le_add_left le _)) _)

theorem lower (chart : ChartFive B) (j : ℕ) (hj : j < 5) (x : CH P 0) :
    properPush B.f a 0 ((c₁ B 0 h ^ j) (pullB B 0 x)) = 0 := by
  have := source_noetherian p B
  suffices (properPush B.f a 0).comp ((c₁ B 0 h ^ j).comp (pullB B 0)) = 0 from
    DFunLike.congr_fun this x
  apply ext_prime
  intro y
  change properPush B.f a 0 ((c₁ B 0 h ^ j) (flatPull B.f 0 (prime 0 y))) = 0
  rw [flatPull_prime]
  apply drop_power
  rw [Flag.projection,height_five B chart]
  have ne : Order.height y ≠ ⊤ := by
    intro e
    exact B.finiteDim (by rw [← Low.height_add (B.f ≫ p) (Flag.liftPoint B.f y),
      height_five B chart,e,top_add,top_add])
  exact (WithTop.add_lt_add_iff_left ne).mpr (by exact_mod_cast hj)

#print axioms lower
end H4.Work.T06
end
