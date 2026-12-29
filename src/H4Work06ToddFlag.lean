import H4Work06ToddLower

/-!
# ファイバーの超平面旗から五乗の順像を計算する

同じ基底点上では重複度一の超平面だけを残す。特殊なファイバーに現れる
他の成分については、残りを切った後にも次元が落ちることを示す。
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

open T04.Surface
open H4.Generic.Cycles.Frame (Op)
open H4.Generic.Cycles.Diagonal (rankSix)
variable (h : Line B.Y)

/-- 各段の切断は前段の一般点に応じて選んでよい。 -/
def FiberFlag : ℕ → B.Y → Prop
  | 0, x => residueDegree B.f x = 1
  | n+1, x => ∃ (s : H4.LM.Bertini.Values B.Y) (y : B.Y) (hy : y ⋖ x),
      h.IsSection s ∧ IsUnit (s x) ∧ B.f y = B.f x ∧
      vanishing hy.1.le ⊔ Ideal.span {s y} = IsLocalRing.maximalIdeal (LocalRing y) ∧
      (∀ t : B.Y, t ⋖ x → B.f t = B.f x → t ≠ y → IsUnit (s t)) ∧ FiberFlag n y

variable [Infinite k] [LocallyOfFiniteType p] (a : DivisorCriterion B.f)

theorem flag_degree (n : ℕ) (x : B.Y) (flag : FiberFlag B h n x)
    (dim : Order.height x = Order.height (B.f x) + n) :
    properPush B.f a 0 ((c₁ B 0 h ^ n) (prime 0 x)) = prime 0 (B.f x) := by
  have := source_noetherian p B
  induction n generalizing x with
  | zero =>
    change residueDegree B.f x = 1 at flag
    have e : properPush B.f a 0 (prime 0 x) =
        (residueDegree B.f x : ℤ) • prime 0 (B.f x) := properPush_single _ _ _ _
    rw [flag,Nat.cast_one,one_smul] at e
    exact e
  | succ n ih =>
    obtain ⟨s,y,hy,hs,hx,eq,mult,other,tail⟩ := flag
    have step (t : B.Y) (ht : t ⋖ x) : Order.height t = Order.height (B.f x) + n := by
      apply WithTop.add_right_cancel (by simp : (1 : ℕ∞) ≠ ⊤)
      rw [height_step B x t ht,dim,Nat.cast_succ,add_assoc]
    let F := (properPush B.f a 0).comp (c₁ B 0 h ^ n)
    have fy : F (prime 0 y) = prime 0 (B.f x) :=
      (ih y tail (by rw [eq]; exact step y hy)).trans (congrArg (prime 0) eq)
    rw [pow_succ]
    change F (first h B.qp 0 (prime 0 x)) = _
    rw [cap_slice B.qp 0 hs hx,← fy,← sub_eq_zero,← map_sub]
    change cl 0 (slice hs x) - cl 0 (Finsupp.single y 1) ∈ F.ker
    rw [← map_sub]
    apply Low.of_primes
    intro t ht
    rw [Finsupp.sub_apply] at ht
    by_cases ty : t = y
    · subst t
      rw [slice_at hs hx,coefficient,dif_pos hy,colength,mult,Moving.maximal_colength,
        Finsupp.single_eq_same] at ht
      exact False.elim (ht (sub_self _))
    rw [Finsupp.single_eq_of_ne ty,sub_zero] at ht
    have cov := slice_supp hs ht
    have ne : B.f t ≠ B.f x := by
      intro e
      exact ht ((slice_at hs hx _).trans (coefficient_unit (other _ cov e ty) _))
    have lt : B.f t < B.f x := ⟨cov.1.le.map B.f.continuous,fun h' =>
      ne (Specializes.antisymm h' (cov.1.le.map B.f.continuous)).eq⟩
    have fin : Order.height t ≠ ⊤ := ne_top_of_le_ne_top B.finiteDim
      (Order.height_mono (show t ≤ genericPoint B.Y from genericPoint_specializes _))
    have e := step t cov
    have hn : Order.height (B.f t) + n + 1 ≤ Order.height t := by
      rw [e,add_right_comm]
      exact add_le_add_left (Order.height_add_one_le lt) _
    apply drop_power B a h n t
    by_contra! bad
    have hh : Order.height t + 1 ≤ Order.height t := (add_le_add_left bad 1).trans hn
    exact ((ENat.lt_add_one_iff fin).mpr le_rfl).not_ge hh

variable [IsIntegral P] [IsLocallyNoetherian P]

theorem top_power (chart : ChartFive B) (flags : ∀ x : P, FiberFlag B h 5 (Flag.liftPoint B.f x))
    (z : CH P 0) : properPush B.f a 0 ((c₁ B 0 h ^ 5) (pullB B 0 z)) = z := by
  have := source_noetherian p B
  suffices (properPush B.f a 0).comp ((c₁ B 0 h ^ 5).comp (pullB B 0)) =
      AddMonoidHom.id _ from DFunLike.congr_fun this z
  apply ext_prime
  intro x
  change properPush B.f a 0 ((c₁ B 0 h ^ 5) (flatPull B.f 0 (prime 0 x))) = prime 0 x
  rw [flatPull_prime,flag_degree B h a _ _ (flags x),Flag.projection]
  rw [Flag.projection,height_five B chart]
  simp

/-- 残る通常の射影束関係は超平面の六次式だけ。 -/
def EulerSix (U : Op P) : Prop :=
  ∀ x : CH P 0, ∑ j ∈ Finset.range 7,
    (c₁ B 0 h ^ (6-j)) (pullB B 0 (rankSix U j x)) = 0

theorem relation (U : Op P) (chart : ChartFive B)
    (flags : ∀ x : P, FiberFlag B h 5 (Flag.liftPoint B.f x)) (euler : EulerSix B h U) :
    ProjectiveRelation U (pullB B 0) (properPush B.f a 0) (c₁ B 0 h) :=
  ⟨lower B a h chart,top_power B h a chart flags,euler⟩

#print axioms flag_degree
#print axioms relation
end H4.Work.T06
end
