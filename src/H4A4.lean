import H4A3

/-! # A4　接束の射影化から Stacks の次元別 Chern 作用を構成する

射影化の全空間の次元から各ファイバーの持ち上げの次元を求める。
Segre 作用を整数で次元別に定義し、法 8 の仮想接束の作用と比較する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Chow TopologicalSpace
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel
open H4.Stacks433 H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.A4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p]

section
variable [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [QuasiCompact p]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]

def RelativeDim (r : ℕ) : Prop :=
  (Order.height (genericPoint B.Y)).toNat = (Order.height (genericPoint X)).toNat + r

omit [QuasiCompact p] in
/-- T06.height_five の任意次元版。必要な数値は一般点での次元差一つ。 -/
theorem lift_height {r : ℕ} (hd : RelativeDim B r) (x : X) :
    Order.height (Flag.liftPoint B.f x) = Order.height x + r := by
  have := source_noetherian p B
  have hf : Order.height (genericPoint X) ≠ ⊤ := by rw [ResidueHeight.tr_point p]; simp
  have hc : Order.coheight x ≠ ⊤ := fun e => hf (by rw [← Low.height_add p x,e,add_top])
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hc
  have e := Low.lift_dim B.f (Flag.conditions_of_geometricallyReduced B.f)
      (Low.graded_of_finiteType (B.f ≫ₘ p)) hn.symm
  have h := congrArg (Nat.cast : ℕ → ℕ∞) hd
  rw [ENat.natCast_toNat B.finiteDim,Nat.cast_add,ENat.natCast_toNat hf] at h
  apply WithTop.add_right_cancel hc
  rw [add_right_comm,Low.height_add p x,← hn,← e,Low.height_add (B.f ≫ₘ p)]
  exact h

omit [QuasiCompact p] in
theorem lift_dim {r : ℕ} (hd : RelativeDim B r) (x : X) :
    dim (B.f ≫ₘ p) (Flag.liftPoint B.f x) = dim p x + r := by
  rw [dim_height,dim_height,lift_height B hd,ResidueHeight.tr_point p x,← ENat.natCast_add,
    ENat.toNat_natCast,ENat.toNat_natCast,Nat.cast_add]

variable [Infinite k] (h : Line B.Y)

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [QuasiCompact p] [GeometricallyIntegral B.f] in
/-- 各一般点を持ち上げて超平面で切った後も、次元が確定している。 -/
theorem homogeneous (t : B.Y) (j : ℕ) :
    letI := source_noetherian p B
    ∃ z : group (B.f ≫ₘ p) (dim (B.f ≫ₘ p) t - (j : ℤ)),
      inCH (B.f ≫ₘ p) 0 _ z = (hyper B h 0 ^ j) (prime 0 t) := by
  have := source_noetherian p B
  induction j with
  | zero =>
    rw [Nat.cast_zero,sub_zero]
    exact ⟨_,inCH_point (B.f ≫ₘ p) 0 t⟩
  | succ j ih =>
    obtain ⟨z,ez⟩ := ih
    rw [Nat.cast_succ,← sub_sub,pow_succ']
    exact ⟨_,(act_on (B.f ≫ₘ p) 0 (line B.qp (frames h)) 1 _ z).symm.trans
      (congrArg (hyper B h 0) ez)⟩

def moments (m : ℤ) (j : ℕ) : AddMonoid.End (CH X m) :=
  (properPush B.f (Work.T03.descend p B) m).comp ((hyper B h m ^ j).comp (pullB B m))

/-- 下段の次元別 Chow 群への順像には Stacks の properPushforward を使う。 -/
theorem moment_in_degree {r : ℕ} (hd : RelativeDim B r) (i : ℕ) (x : X) :
    ∃ z : group p (dim p x - i), inCH p 0 _ z = moments B h 0 (r+i) (prime 0 x) := by
  have := source_noetherian p B
  have hz := homogeneous B h (Flag.liftPoint B.f x) (r+i)
  rw [lift_dim B hd,Nat.cast_add,show dim p x + r - ((r : ℤ) + i) = dim p x - i by omega] at hz
  obtain ⟨z,ez⟩ := hz
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨QuotientAddGroup.mk (properPushforward (fieldBase k) (B.f ≫ₘ p) p B.f rfl _ b),?_⟩
  change _ = properPush B.f (Work.T03.descend p B) 0
      ((hyper B h 0 ^ (r+i)) (flatPull B.f 0 (prime 0 x)))
  rw [flatPull_prime,← ez]
  exact push_commutes (fieldBase k) _ p p B.f b

def segreSeries (r : ℕ) : Series p := fun d i =>
  (component p (d-i)).comp ((moments B h 0 (r+i)).comp (inCH p 0 d))

theorem segre_act {r : ℕ} (hd : RelativeDim B r) (m : ℤ) (i : ℕ) :
    act p m (segreSeries B h r) i = moments B h m (r+i) := by
  have := source_noetherian p B
  apply ext_prime
  intro x
  rw [← inCH_point p m,act_on,inCH_point]
  change inCH p m _ (component p _ (moments B h 0 (r+i)
    (inCH p 0 _ (QuotientAddGroup.mk (A3.point p x))))) = _
  obtain ⟨z,ez⟩ := moment_in_degree B h hd i x
  rw [inCH_point,← ez,component_self,← inCH_reduce,ez]
  change reduce m (properPush B.f (Work.T03.descend p B) 0
      ((hyper B h 0 ^ (r+i)) (flatPull B.f 0 (prime 0 x)))) =
    properPush B.f (Work.T03.descend p B) m
      ((hyper B h m ^ (r+i)) (flatPull B.f m (prime m x)))
  rw [flatPull_prime,flatPull_prime,power_reduce B h m,properPush_reduce]

#print axioms segre_act
end

section
variable [Infinite k] [IsIntegral X] [IsIntegral Y] [AlgebraicGeometry.IsNoetherian X]
    [QuasiCompact p] {s : Y ⟶ Spec (.of k)} {g : X ⟶ Y} (A : Projectivization s p g)

/-- 階数の確認は射影化の全空間で一回行う。 -/
def ExpectedDim : Prop := RelativeDim A.space (Order.height (genericPoint Y)).toNat

def tangent : Series p :=
  six p 0 * gradedRightInv (six p
    (segreSeries A.space A.hyperplane (Order.height (genericPoint Y)).toNat))

theorem tangent_act (hd : ExpectedDim A) (a : PrincipalNorm A.space.f) :
    act p 8 (tangent A) = chernT A a := by
  have e : act p 8 (segreSeries A.space A.hyperplane (Order.height (genericPoint Y)).toNat)
      = segreT A a := by
    funext i
    rw [segre_act A.space A.hyperplane hd,moments,hyper_eq]
    rfl
  have z : act p 8 0 = fun _ => 0 :=
    funext fun i => act_vanish p 8 0 i (fun _ => rfl)
  funext i
  rw [tangent,A3.virtual,e,z]
  rfl

#print axioms tangent_act
end

section
variable [Infinite k] [IsIntegral X] (M : Models p)

/-- 二つの射影化の一般点での数値だけを要求する。 -/
def Dimensions : Prop :=
  ∀ W : Source p, ExpectedDim (M W).1 ∧ ExpectedDim (M W).2

def virtualTangent (W : Source p) : Series (W.f ≫ₘ p) :=
  letI := source_noetherian p W
  six (W.f ≫ₘ p) (tangent (M W).1) *
    gradedRightInv (six (W.f ≫ₘ p) (tangent (M W).2))

/-- 源と標的の接束から作った Stacks の作用は、H4 の既存の cap に一致。 -/
theorem cap_act (hd : Dimensions M) (W : Source p) :
    letI := source_noetherian p W
    act (W.f ≫ₘ p) 8 (virtualTangent M W) = cap M projections W := by
  have := source_noetherian p W
  funext i
  change act (W.f ≫ₘ p) 8
    (six _ (tangent (M W).1) * gradedRightInv (six _ (tangent (M W).2))) i = _
  rw [A3.virtual,tangent_act _ (hd W).1 ((projections W).source _),
    tangent_act _ (hd W).2 ((projections W).source _)]
  rfl

theorem cap_reduce (hd : Dimensions M) (W : Source p) (i : ℕ) (z : CH W.Y 0) :
    letI := source_noetherian p W
    reduce 8 (act (W.f ≫ₘ p) 0 (virtualTangent M W) i z) =
      cap M projections W i (reduce 8 z) := by
  have := source_noetherian p W
  rw [act_reduce,cap_act M hd]

#print axioms cap_act
#print axioms cap_reduce
end

end H4.Stacks433.A4


namespace H4.Stacks433.A5
open H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y : Scheme.{0}}

section
variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [CompactSpace X]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [CompactSpace Y]
    (j : X ⟶ Y) [IsClosedImmersion j]

/-- 閉埋め込みは高さを保つので、構造射の合成の等式で次数を運ぶ必要がない。 -/
def push (d : ℤ) : group p d →+ group q d :=
  (component q d).comp ((closedPush j 0).comp (inCH p 0 d))

theorem push_on (m d : ℤ) (z : group p d) :
    inCH q m d (push p q j d z) = closedPush j m (inCH p m d z) := by
  let F := fun i => (inCH q m i).comp (push p q j i)
  have e : assemble p F m (multiple_zero m) = closedPush j m := by
    apply ext_prime
    intro x
    have dx : dim p x = dim q (j x) := by rw [dim_height,dim_height,closed_height]
    rw [← inCH_point p m,assemble_apply]
    change inCH q m _ (component q _ (closedPush j 0
      (inCH p 0 _ (QuotientAddGroup.mk (A3.point p x))))) =
        closedPush j m (inCH p m _ (QuotientAddGroup.mk (A3.point p x)))
    have hj (r : ℤ) : closedPush j r (prime r x) = prime r (j x) := closedPush_single j r x 1
    rw [inCH_point,inCH_point,hj,hj,dx,← inCH_point q 0,
      component_self,inCH_point]
  rw [← e,assemble_apply]
  rfl

end

variable [Infinite k] [IsIntegral X] {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p]
    (M : Models p)

theorem constant (W : Source p) (d : ℤ) :
    virtualTangent M W d 0 = (1 : Series (W.f ≫ₘ p)) d 0 := by
  have := source_noetherian p W
  have z : A3.act (W.f ≫ₘ p) 0 (virtualTangent M W) 0 = 1 := by
    unfold virtualTangent
    rw [A3.virtual,Todd.virtual_zero]
  apply AddMonoidHom.ext
  intro x
  apply A3.injective (W.f ≫ₘ p) _
  rw [← act_on,← act_on,z,act_one_zero]

/-- A5 を Stacks の整数 Chow 群上で表したもの。六次より上の係数は不要。 -/
def GradedWhitney : Prop :=
  ∀ {W : Source p} {l : Line W.Y} (c : Component p W), Normal l c →
    letI := c.closed
    letI := source_noetherian p W
    letI := source_noetherian p c.D
    let f := push (c.D.f ≫ₘ p) (W.f ≫ₘ p) c.i
    ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∀ d : ℤ, ∀ z : group (c.D.f ≫ₘ p) d,
      f (d-n) ((A3.line c.D.qp (frames (l.pull c.i)) * virtualTangent M c.D) d n z) =
        virtualTangent M W d n (f d z)

theorem normal (hd : Dimensions M) (hg : GradedWhitney M) : NormalWhitney M projections := by
  intro W l c hc n hn ht
  have := c.closed
  have := source_noetherian p W
  have := source_noetherian p c.D
  let a := A3.line c.D.qp (frames (l.pull c.i)) * virtualTangent M c.D
  have ha : A3.act (c.D.f ≫ₘ p) 8 a n =
      addLine (cap M projections c.D) (c₁ c.D 8 (l.pull c.i)) n := by
    unfold a
    rw [whitney_line c.D.qp _ _ (constant M c.D),cap_act M hd]
    rfl
  rw [← ha,← cap_act M hd W]
  suffices (closedPush c.i 8).comp (A3.act (c.D.f ≫ₘ p) 8 a n) =
      (A3.act (W.f ≫ₘ p) 8 (virtualTangent M W) n).comp (closedPush c.i 8) from
    fun z => DFunLike.congr_fun this z
  apply ext_classes (c.D.f ≫ₘ p)
  intro d z
  unfold a
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,act_on,
    ← push_on _ (W.f ≫ₘ p),← push_on _ (W.f ≫ₘ p),act_on,hg c hc n hn ht]

#print axioms normal
end H4.Stacks433.A5

namespace H4.Stacks433.A7
open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]

/-- 基底が体上固有でなくても、源から有限剰余次数の点が一つ取れる。 -/
private theorem finite_point (W : Source p) : ∃ x : W.Y, residueDegree W.f x ≠ 0 := by
  have := source_noetherian p W
  obtain ⟨x,_,hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α:=W.Y))
  have : IsClosedImmersion (W.Y.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have := LocallyOfFiniteType.jacobsonSpace p
  have hf : IsFinite (W.Y.fromSpecResidueField x ≫ₘ W.f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  refine ⟨x,Nat.ne_of_gt ?_⟩
  rw [residueDegree,fieldDegree_pos_iff,← IsFinite.SpecMap_iff (W.f.residueFieldMap x)]
  have h : IsFinite (Spec.map (W.f.residueFieldMap x) ≫ₘ X.fromSpecResidueField (W.f x)) := by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    exact hf
  exact IsFinite.of_comp _ (X.fromSpecResidueField (W.f x))

/-- 一点の有限剰余次数を利用して W 上での相対次元を計算する。 -/
theorem total_dim_of_height (n : ℕ)
    (height : ∀ x : X, Order.height (Flag.liftPoint B.f x) = Order.height x + n)
    (W : Source p) :
    (totalSpace B W).dim = W.dim + n := by
  let q := pullback.fst W.f B.f
  have := source_noetherian p W
  have : IsIntegral (pullback W.f B.f) := inferInstance
  obtain ⟨x,hx⟩ := finite_point W
  obtain ⟨e,d⟩ := Work.T05.Degree.degree_lift (IsPullback.of_hasPullback W.f B.f) x
  have ht : Order.height (Flag.liftPoint q x) = Order.height x + n := by
    unfold q
    rw [← ResidueHeight.height_image (B.f ≫ₘ p) (pullback.snd W.f B.f) _ (by rw [d]; exact hx),e,
      height,ResidueHeight.height_image p W.f x hx]
  have fin : Order.coheight x ≠ ⊤ := fun eq => W.finiteDim
    (by rw [← Low.height_add (W.f ≫ₘ p) x,eq,add_top])
  obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp fin
  have hc := Low.lift_dim q (Flag.conditions_of_geometricallyReduced q)
    (Low.graded_of_finiteType (q ≫ₘ W.f ≫ₘ p)) hr.symm
  have eq : Order.height (genericPoint ↥(pullback W.f B.f)) =
      Order.height (genericPoint W.Y) + n := by
    rw [← Low.height_add (q ≫ₘ W.f ≫ₘ p) (Flag.liftPoint q x),ht,hc,hr,
      add_right_comm,Low.height_add (W.f ≫ₘ p)]
  have a := congrArg ENat.toNat eq
  rw [← ENat.natCast_toNat W.finiteDim,← ENat.natCast_add,ENat.toNat_natCast] at a
  exact a

theorem total_dim (h : Line B.Y) (n : ℕ)
    (flags : ∀ x : X, FiberFlag B h n (Flag.liftPoint B.f x)) (W : Source p) :
    (totalSpace B W).dim = W.dim + n := by
  apply total_dim_of_height B n _ W
  intro x
  rw [flag_height B h n _ (flags x),Flag.projection]

#print axioms total_dim

open H4.LM.Truncated H4.LM.Corrected
variable [Infinite k] [CharZero k] [IsIntegral X] [IsLocallyNoetherian X]
  [QuasiCompact p] [CompactSpace X]

/-- 指定した整数作用 Q について、必要な比較は素サイクル上の第 1–8 項を法 8 で行えば足りる。 -/
def of_head_mod8 (D : ChernData p) (h : Line B.Y)
    (dim : ∀ W, (totalSpace B W).dim = W.dim + 5)
    (Q : ℕ → AddMonoid.End (CH X 0))
    (head : ∀ i : ℕ, 0 < i → i ≤ 8 → ∀ x : X, reduce 8
      (properPush B.f (D.descend B) 0 ((c₁ B 0 h ^ (5+i)) (pullB B 0 (prime 0 x)))) =
        reduce 8 (Q i (prime 0 x)))
    (w : Whitney D)
    (rel : ∀ W, Relative B D W ((projections B).source (square B W))) :
    Operators D.terms Q where
  linear i := Work.T06.linear (bundleOp B D h i)
  quadratic i := Work.T06.quadratic (bundleOp B D h i)
  on_gen i hi hi' W _ _ := by
    have coeff : multiply (Q i) (Work.T06.linear (bundleOp B D h i))
        (Work.T06.quadratic (bundleOp B D h i)) = bundleOp B D h i := by
      apply coefficients _ _ (bundle_t B D h i)
      intro x
      obtain ⟨y,rfl⟩ := reduce_surjective 8 x
      rw [bundle_head,mod8End_reduce]
      suffices (reduce 8).comp ((properPush B.f (D.descend B) 0).comp
          ((c₁ B 0 h ^ (5+i)).comp (pullB B 0))) = (reduce 8).comp (Q i) from
        DFunLike.congr_fun this y
      apply ext_prime
      exact head i hi hi'
    rw [coeff,on_gen_eq B D W _ (rel W)]
    have g : Corrected.codim W + i = Corrected.codim (totalSpace B W) +
        ((List.replicate (5+i) (h.pull (square B W).f)).length : ℤ) := by
      rw [Corrected.codim,Corrected.codim,dim W,List.length_replicate]
      omega
    rw [g]
    exact Work.T06.closed D w _ _

/-- 順像そのものを整数作用 Q とする場合、必要な次元は一般点で一回確認すればよい。
    U₆ の Chern 作用との同定はこの構成に含めない。 -/
def from_moments (M : Models p) (h : Line B.Y) (hd : A4.RelativeDim B 5)
    (cuts : CutWhitney projections M) (bundle : BundleWhitney B M projections) :
    letI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
    Operators (chernData M).terms (A3.act p 0 (A4.segreSeries B h 5)) := by
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  refine of_head_mod8 B (chernData M) h (total_dim_of_height B 5 (A4.lift_height B hd)) _ ?_
    (whitney M projections (fun W => Work.T03.norm_formula p W.f) (Work.T03.curve_degree p)
      (normal_whitney projections M cuts))
    (relative B M projections (fun W => Work.T03.norm_formula p W.f)
      (Work.T03.curve_degree p) bundle)
  intro i _ _ x
  rw [A4.segre_act B h hd,A4.moments,hyper_eq]
  rfl

#print axioms of_head_mod8
#print axioms from_moments

/-- A7 の定数項と二つの補正項。旗があれば ChartFive は不要。 -/
def operators (D : ChernData p) (h : Line B.Y) (a : Series p)
    (flags : ∀ x : X, FiberFlag B h 5 (Flag.liftPoint B.f x))
    (euler : EulerSix B h (A3.act p 0 a)) (w : Whitney D)
    (rel : ∀ W, Relative B D W ((projections B).source (square B W))) :
    Operators D.terms (A3.act p 0 (gradedRightInv (six p a))) := by
  refine of_head_mod8 B D h (A7.total_dim B h 5 flags) _ ?_ w rel
  intro i _ _ x
  rw [← hyper_eq]
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  exact congrArg (reduce 8) (segre_six B h a flags euler 0 i (prime 0 x))

def from_models (M : Models p) (h : Line B.Y) (a : Series p)
    (flags : ∀ x : X, FiberFlag B h 5 (Flag.liftPoint B.f x))
    (euler : EulerSix B h (A3.act p 0 a))
    (cuts : CutWhitney projections M) (bundle : BundleWhitney B M projections) :
    Operators (chernData M).terms (A3.act p 0 (gradedRightInv (six p a))) :=
  A7.operators B (chernData M) h a flags euler
    (whitney M projections (fun W => Work.T03.norm_formula p W.f) (Work.T03.curve_degree p)
      (normal_whitney projections M cuts))
    (relative B M projections (fun W => Work.T03.norm_formula p W.f)
      (Work.T03.curve_degree p) bundle)

#print axioms from_models

/-- 次元別の切断公式を使う入口。整数で計算した Chern 作用を法 8 へ送る。 -/
def from_graded (M : Models p) (hd : A4.Dimensions M) (h : Line B.Y) (a : Series p)
    (flags : ∀ x : X, FiberFlag B h 5 (Flag.liftPoint B.f x))
    (euler : EulerSix B h (A3.act p 0 a))
    (cuts : A5.GradedWhitney M) (bundle : BundleWhitney B M projections) :
    Operators (chernData M).terms (A3.act p 0 (gradedRightInv (six p a))) :=
  A7.operators B (chernData M) h a flags euler
    (whitney M projections (fun W => Work.T03.norm_formula p W.f) (Work.T03.curve_degree p)
      (A5.normal M hd cuts))
    (relative B M projections (fun W => Work.T03.norm_formula p W.f)
      (Work.T03.curve_degree p) bundle)

#print axioms from_graded
end H4.Stacks433.A7
end
