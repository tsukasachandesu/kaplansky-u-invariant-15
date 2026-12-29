import H4A3

/-! # A3　直線束の双対と分裂後の Chern 作用

局所枠を逆にして双対を作る。直線因子の積の順序を変えずに
第 i 係数の符号と階数を超える項の消滅を求める。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology Stacks.Chow
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.Work.T06
namespace H4.Stacks433.A3
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {X : Scheme.{0}}

def dual (l : Line X) : Line X where
  chart := l.chart
  mem := l.mem
  frame i := (l.frame i)⁻¹
  regular i j z hi hj := by
    rw [div_eq_mul_inv,inv_inv,mul_comm,← div_eq_mul_inv]
    exact l.regular j i z hj hi

variable {k : Type} [Field k] [Infinite k]
  {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
  [AlgebraicGeometry.IsNoetherian X] (qp : QuasiProjective p)

omit [QuasiCompact p] in
theorem first_dual (l : Line X) (m : ℤ) :
    Work.T06.first (dual l) qp m = -Work.T06.first l qp m := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Work.T06.first_tensor]
  apply ext_prime
  intro x
  rw [Work.T06.first,Work.T04.first_prime,AddMonoidHom.zero_apply]
  have e : (frames ((dual l).tensor l)).frameCycle x = 0 := by
    ext y
    rw [Finsupp.zero_apply]
    by_cases h : y ⋖ x
    · rw [H4.Generic.Cycles.Frames.frameAt _ h]
      apply ordAt_zero h _ 1 isUnit_one
      rw [ratio,map_one]
      simp only [Line.tensor,dual,inv_mul_cancel,div_self',Units.val_one]
    exact H4.Generic.Cycles.Frames.frameAway _ h
  rw [H4.Generic.Cycles.Frames.firstPrime,e,QuotientAddGroup.mk_zero]

/-- Stacks の積による全 Chern 作用。 -/
def splitSeries : List (Line X) → Series p
  | [] => 1
  | l :: ls => line qp (frames l) * splitSeries ls

theorem split_zero (ls : List (Line X)) (d : ℤ) :
    splitSeries qp ls d 0 = (1 : Series p) d 0 := by
  induction ls generalizing d with
  | nil => rfl
  | cons l ls ih =>
    apply AddMonoidHom.ext
    intro x
    apply A3.injective p _
    rw [← act_on,← act_on,splitSeries,whitney_line qp _ _ ih,addLine,act_one_zero]

theorem split_cons (l : Line X) (ls : List (Line X)) (m : ℤ) (i : ℕ) :
    act p m (splitSeries qp (l :: ls)) i =
      addLine (act p m (splitSeries qp ls)) (Work.T06.first l qp m) i :=
  whitney_line qp (frames l) _ (split_zero qp ls) m i

theorem split_append (ls ts : List (Line X)) (m : ℤ) (i : ℕ) :
    act p m (splitSeries qp (ls ++ ts)) i =
      ∑ j ∈ Finset.range (i+1),
        act p m (splitSeries qp ls) (i-j) * act p m (splitSeries qp ts) j := by
  rw [← act_mul]
  suffices splitSeries qp (ls ++ ts) = splitSeries qp ls * splitSeries qp ts by rw [this]
  induction ls with
  | nil => rw [List.nil_append,splitSeries,one_mul]
  | cons l ls ih => rw [List.cons_append,splitSeries,splitSeries,ih,mul_assoc]

theorem split_vanish (ls : List (Line X)) (m : ℤ) {i : ℕ} (hi : ls.length < i) :
    act p m (splitSeries qp ls) i = 0 := by
  induction ls generalizing i with
  | nil => exact act_vanish p m 1 i (gradedCap_one_of_ne hi.ne')
  | cons l ls ih =>
    rw [List.length_cons] at hi
    cases i with
    | zero => omega
    | succ i =>
      rw [split_cons,addLine,ih (i:=i+1) (by omega),ih (i:=i) (by omega),mul_zero]
      exact zero_add (0 : AddMonoid.End (CH X m))

private theorem sign_step {R : Type} [Ring R] (x y z : R) (i : ℕ) :
    ((-1 : ℤ)^(i+1)) • x + (-y) * (((-1 : ℤ)^i) • z) =
      ((-1 : ℤ)^(i+1)) • (x + y*z) := by
  rw [smul_add,mul_smul_comm,neg_mul,smul_neg,pow_succ,mul_neg_one,neg_smul,neg_smul]

theorem split_dual (ls : List (Line X)) (m : ℤ) (i : ℕ) :
    act p m (splitSeries qp (ls.map dual)) i =
      ((-1 : ℤ)^i) • act p m (splitSeries qp ls) i := by
  induction ls generalizing i with
  | nil =>
    cases i with
    | zero => rw [List.map_nil,pow_zero,one_zsmul]
    | succ i =>
      rw [List.map_nil,split_vanish qp [] m (Nat.succ_pos i)]
      exact (smul_zero ((-1 : ℤ)^(i+1)) : _ • (0 : AddMonoid.End (CH X m)) = 0).symm
  | cons l ls ih =>
    rw [List.map_cons,split_cons,split_cons,first_dual]
    cases i with
    | zero => rw [addLine,addLine,pow_zero,one_zsmul]
    | succ i =>
      rw [addLine,addLine,ih,ih]
      exact sign_step _ _ _ _

#print axioms first_dual
#print axioms split_append
#print axioms split_vanish
#print axioms split_dual

section
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (h : Line B.Y) (n : ℕ)
    (flags : ∀ x : X, FiberFlag B h n (Flag.liftPoint B.f x)) (m : ℤ)

omit [QuasiCompact p] in
include h n flags in
theorem pull_injective : Function.Injective (pullB B m) := by
  have left (x : CH X m) :
      properPush B.f (Work.T03.descend p B) m ((hyper B h m ^ n) (pullB B m x)) = x :=
    (projection_formula B h n flags m n le_rfl x).trans (if_pos rfl)
  intro x y e
  exact (left x).symm.trans ((congrArg (fun z =>
    properPush B.f (Work.T03.descend p B) m ((hyper B h m ^ n) z)) e).trans (left y))

/-- 射影束に引き戻したときの直線因子による表示。 -/
def Splits (a : Series p) (ls : List (Line B.Y)) : Prop :=
  letI := source_noetherian p B
  ∀ i z, pullB B m (act p m a i z) =
    act (B.f ≫ₘ p) m (splitSeries B.qp ls) i (pullB B m z)

theorem Splits.dual (inj : Function.Injective (pullB B m)) (a b : Series p) (ls : List (Line B.Y))
    (ha : Splits B m a ls) (hb : Splits B m b (ls.map dual)) (i : ℕ) :
    act p m b i = ((-1 : ℤ)^i) • act p m a i := by
  have := source_noetherian p B
  apply AddMonoidHom.ext
  intro z
  apply inj
  rw [hb i z,split_dual]
  change ((-1 : ℤ)^i) • act (B.f ≫ₘ p) m (splitSeries B.qp ls) i (pullB B m z) =
    pullB B m (((-1 : ℤ)^i) • act p m a i z)
  rw [map_zsmul,ha i z]

theorem Splits.whitney (inj : Function.Injective (pullB B m)) (a b c : Series p) (ls ts : List (Line B.Y))
    (ha : Splits B m a ls) (hb : Splits B m b ts) (hc : Splits B m c (ls ++ ts))
    (i : ℕ) : act p m c i = act p m (a*b) i := by
  have := source_noetherian p B
  apply AddMonoidHom.ext
  intro z
  apply inj
  rw [hc i z,split_append,act_mul,AddMonoidHom.finsetSum_apply,AddMonoidHom.finsetSum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change act (B.f ≫ₘ p) m (splitSeries B.qp ls) (i-j)
      (act (B.f ≫ₘ p) m (splitSeries B.qp ts) j (pullB B m z)) =
    pullB B m (act p m a (i-j) (act p m b j z))
  rw [ha (i-j) _,hb j _]

theorem Splits.vanish (inj : Function.Injective (pullB B m)) (a : Series p) (ls : List (Line B.Y)) (ha : Splits B m a ls)
    {i : ℕ} (hi : ls.length < i) : act p m a i = 0 := by
  have := source_noetherian p B
  apply AddMonoidHom.ext
  intro z
  apply inj
  rw [ha i z,split_vanish B.qp ls m hi,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,map_zero]

include h n flags in
theorem dual_of_split (a b : Series p) (ls : List (Line B.Y))
    (ha : Splits B m a ls) (hb : Splits B m b (ls.map dual)) (i : ℕ) :
    act p m b i = ((-1 : ℤ)^i) • act p m a i :=
  Splits.dual B m (pull_injective B h n flags m) a b ls ha hb i

include h n flags in
theorem whitney_of_split (a b c : Series p) (ls ts : List (Line B.Y))
    (ha : Splits B m a ls) (hb : Splits B m b ts) (hc : Splits B m c (ls ++ ts))
    (i : ℕ) : act p m c i = act p m (a*b) i :=
  Splits.whitney B m (pull_injective B h n flags m) a b c ls ts ha hb hc i

include h n flags in
theorem vanish_of_split (a : Series p) (ls : List (Line B.Y)) (ha : Splits B m a ls)
    {i : ℕ} (hi : ls.length < i) : act p m a i = 0 :=
  Splits.vanish B m (pull_injective B h n flags m) a ls ha hi

#print axioms vanish_of_split
#print axioms dual_of_split
#print axioms whitney_of_split
end

end H4.Stacks433.A3
end
