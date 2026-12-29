import H4A3Base
import StacksFrontier.AlgebraicGeometry.Chow.ChernWhitney.GradedIntertwining
import H4Work06Todd
import H4FlagPlaneCut
import H4FlagFlatChern

/-! # A3　Stacks の次数別 Chow 群と H4 の Chern 作用 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Chow TopologicalSpace
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel
open H4.Stacks433
namespace H4.Stacks433.A3
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y : Scheme.{0}}

/- ## H4 の主因子から Stacks の次元別有理同値へ -/
section
open Work.T03
variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [CompactSpace X]

omit [CompactSpace X] in
theorem subscheme_point (x : X) :
    ∃ V : X.IdealSheafData, ∃ _ : IsIntegral V.subscheme,
      V.subschemeι (genericPoint V.subscheme) = x := by
  obtain ⟨D,i,hD,hi,rfl⟩ := existsIntegralClosure x
  have := image_integral i
  have : IsProper (i.toImage ≫ₘ i.imageι) := by rw [i.toImage_imageι]; infer_instance
  have := IsProper.of_comp i.toImage i.imageι
  refine ⟨i.ker,inferInstance,?_⟩
  change i.imageι (genericPoint i.image) = _
  rw [← generic_eq i.toImage,← Scheme.Hom.comp_apply,i.toImage_imageι]

private theorem finite_map {Y : Scheme.{0}} [CompactSpace Y] (i : Y ⟶ X)
    [IsClosedImmersion i] (z : AlgebraicCycle Y ℤ) :
    finiteCycles X (AlgebraicCycle.map i (dim (i ≫ₘ p)) (dim p) z) =
      directImage i (finiteCycles Y z) := by
  ext y
  rw [push_apply p i]
  change AlgebraicCycle.map _ _ _ z y = _
  simp only [AlgebraicCycle.map,Function.locallyFinsupp.map_apply,AlgebraicCycle.mapCoeff]
  apply finsum_congr
  intro x
  by_cases h : i.residueDegree x = 0
  · simp [h]
  · simp only [dim,dim_eq (fieldBase k) p i x h,↓reduceIte]
    rfl

private theorem back {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (v : Sˣ) :
    ∃ g : Rˣ, e g.val = v.val :=
  ⟨Units.map e.symm.toMonoidHom v,e.apply_symm_apply _⟩

theorem principal_rep {z : Z X} (h : Principal z) :
    ∃ (d : ℤ) (b : CycleGroup (fieldBase k) p d), finiteCycles X b.val = z ∧
      (QuotientAddGroup.mk b : group p d) = 0 := by
  obtain ⟨x,u,hu,hs,ho⟩ := h
  obtain ⟨V,hV,rfl⟩ := subscheme_point x
  let i := V.subschemeι
  let t := genericPoint V.subscheme
  let d := dim p (i t) - 1
  let b := (cycles (fieldBase k) p d).symm ⟨z,fun y hy => by
    change dim p y = dim p (i t) - 1
    rw [dim_step p (hs y hy),add_sub_cancel_right]⟩
  have bz : finiteCycles X b.val = z := (finiteCycles X).apply_symm_apply _
  obtain ⟨w,hw,ew⟩ := restrict_divisor i t hu.unit z ⟨hs,ho⟩
  have := QuasiCompact.compactSpace_of_compactSpace i
  have := LocallyOfFiniteType.isLocallyNoetherian (i ≫ₘ p)
  let v := pullUnit i t hu.unit
  let e := (rationalFunctionsEquivFunctionField V.subscheme).1
  obtain ⟨g,he⟩ := back e (v : V.subscheme.functionFieldˣ)
  have hw' : finiteCycles V.subscheme (principalCycle V.subscheme v.val) = w :=
    (show DivOf t v (finiteCycles V.subscheme (principalCycle V.subscheme v.val)) from
      (divOf_iff_ord (i ≫ₘ p) v _).mpr (fun _ => rfl)).unique hw
  have eq : b.val = principalDivisorPushforward (fieldBase k) p V hV g := by
    apply (finiteCycles X).injective
    change _ = finiteCycles X (AlgebraicCycle.map i (dim (i ≫ₘ p)) (dim p)
      (principalCycle V.subscheme (e g.val)))
    rw [bz,finite_map,he,hw',ew]
  refine ⟨d,b,bz,(QuotientAddGroup.eq_zero_iff b).mpr ?_⟩
  change IsRationallyEquivalentToZero (fieldBase k) p d b
  refine ⟨Unit,fun _ => V,fun _ => hV,fun _ => ?_,fun _ =>
    ⟨Set.univ,Filter.univ_mem,Set.toFinite _⟩,fun _ => g,fun x => ?_⟩
  · rw [schemeDeltaDimension_eq_genericPoint]
    change (dim (i ≫ₘ p) t : EInt) = _
    have hdeg : i.residueDegree t = 1 := residueDegree_closed i t
    rw [dim,dim_eq (fieldBase k) p i t (by rw [hdeg]; decide)]
    simp [d,dim]
  · simp [principalDivisorFamilyCoefficient,finsum_eq_sum_of_fintype,eq]

#print axioms principal_rep
end

/- ## 次元別の整数 Chow 群から係数 m の H4 への作用

主因子が一つの次元に属することを使い、各次元の加法写像を一括して降ろす。
-/
section
variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [CompactSpace X]

abbrev cg (d : ℤ) := CycleGroup (fieldBase k) p d

def point (x : X) : cg p (dim p x) := by
  classical
  refine (cycles (fieldBase k) p _).symm ⟨Finsupp.single x 1,fun y h => ?_⟩
  by_cases e : x = y
  · subst y; rfl
  exact (h (Finsupp.single_eq_of_ne (Ne.symm e))).elim

def inCH (m : ℤ) (d : ℤ) : group p d →+ CH X m :=
  (reduce m).comp (toH4 (fieldBase k) p d p)

theorem inCH_mk (m d : ℤ) (b : cg p d) :
    inCH p m d (QuotientAddGroup.mk b) = cl m (finiteCycles X b.val) := rfl

omit [QuasiCompact p] in
theorem point_val (x : X) : finiteCycles X (point p x).val = Finsupp.single x 1 :=
  (finiteCycles X).apply_symm_apply _

theorem inCH_point (m : ℤ) (x : X) :
    inCH p m (dim p x) (QuotientAddGroup.mk (point p x)) = prime m x := by
  rw [inCH_mk,point_val]; rfl

section
variable {A : Type} [AddCommGroup A] (F : ∀ d, group p d →+ A)
def atPoint (x : X) : A := F (dim p x) (QuotientAddGroup.mk (point p x))

omit [QuasiCompact p] in
theorem atPoint_linear (d : ℤ) (b : cg p d) :
    linear (atPoint p F) (finiteCycles X b.val) = F d (QuotientAddGroup.mk b) := by
  classical
  generalize hz : finiteCycles X b.val = z
  induction z using Finsupp.induction generalizing b with
  | zero =>
    have hb : b = 0 := Subtype.ext ((finiteCycles X).injective (hz.trans (map_zero _).symm))
    rw [hb,map_zero,QuotientAddGroup.mk_zero,map_zero]
  | @single_add x n z hx hn ih =>
    have ex : dim p x = d := (cycles (fieldBase k) p d b).property x (by
      change finiteCycles X b.val x ≠ 0
      rw [hz,Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.notMem_support_iff.mp hx,add_zero]
      exact hn)
    subst d
    have hrest : finiteCycles X (b - n • point p x).val = z := by
      change finiteCycles X (b.val - n • (point p x).val) = z
      rw [map_sub,map_zsmul,hz,point_val,Finsupp.smul_single,zsmul_eq_mul,Int.cast_id,mul_one,
        add_sub_cancel_left]
    have h := ih _ hrest
    rw [map_add,linear_single,h,QuotientAddGroup.mk_sub,QuotientAddGroup.mk_zsmul,map_sub,map_zsmul]
    unfold atPoint
    abel

def assemble (m : ℤ) (torsion : ∀ a : A, m • a = 0) : CH X m →+ A :=
  H4.Generic.Cycles.Product.descend (atPoint p F) (by
    intro z hz
    obtain ⟨d,b,rfl,hb⟩ := principal_rep p hz
    rw [atPoint_linear,hb,map_zero]) torsion

theorem assemble_apply (m : ℤ) (torsion : ∀ a : A, m • a = 0) (d : ℤ) (x : group p d) :
    assemble p F m torsion (inCH p m d x) = F d x := by
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact atPoint_linear p F d b

theorem ext_classes {m : ℤ} {f g : CH X m →+ A}
    (e : ∀ d (x : group p d), f (inCH p m d x) = g (inCH p m d x)) : f = g := by
  apply ext_prime
  intro x
  rw [← inCH_point p]
  apply e
end

def component (d : ℤ) : CH X 0 →+ group p d :=
  assemble p (fun e => if h : e = d then (gradedDegreeCast (group p) h).toAddMonoidHom else 0) 0 (fun x => zero_zsmul x)

theorem component_self (d : ℤ) (x : group p d) :
    component p d (inCH p 0 d x) = x := by
  rw [component,assemble_apply,dif_pos rfl]; rfl

theorem component_other {d e : ℤ} (h : e ≠ d) (x : group p e) :
    component p d (inCH p 0 e x) = 0 := by
  rw [component,assemble_apply,dif_neg h]; rfl

theorem injective (d : ℤ) : Function.Injective (inCH p 0 d) :=
  Function.LeftInverse.injective (component_self p d)

#print axioms assemble_apply
#print axioms injective
end

/- ## Stacks の次元付き作用を H4 の整数・有限係数の作用にする

Stacks の積の順序を保ったまま、各次数の transport を H4 で消す。
-/
section
variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [CompactSpace X]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [CompactSpace Y]

theorem inCH_cast (m : ℤ) {d e : ℤ} (h : d = e) (x : group p d) :
    inCH p m e (gradedDegreeCast (group p) h x) = inCH p m d x := by
  subst e; rfl

abbrev Series := GradedCapFamily (group p)

def act (m : ℤ) (a : Series p) (i : ℕ) : AddMonoid.End (CH X m) :=
  assemble p (fun d => (inCH p m _).comp (a d i)) m (multiple_zero m)

theorem act_on (m : ℤ) (a : Series p) (i : ℕ) (d : ℤ) (x : group p d) :
    act p m a i (inCH p m d x) = inCH p m _ (a d i x) :=
  assemble_apply p (fun e => (inCH p m _).comp (a e i)) m (multiple_zero m) d x

private theorem mul_eval {B : Type} [AddCommGroup B] (u v : AddMonoid.End B) (x : B) :
    (u * v) x = u (v x) := rfl

theorem inCH_reduce (m d : ℤ) (x : group p d) :
    reduce m (inCH p 0 d x) = inCH p m d x := by
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [inCH_mk,inCH_mk]
  rfl

theorem act_reduce (m : ℤ) (a : Series p) (i : ℕ) (z : CH X 0) :
    reduce m (act p 0 a i z) = act p m a i (reduce m z) := by
  suffices (reduce m).comp (act p 0 a i) = (act p m a i).comp (reduce m) from
    DFunLike.congr_fun this z
  apply ext_classes p
  intro d x
  rw [AddMonoidHom.comp_apply,act_on,AddMonoidHom.comp_apply,inCH_reduce,inCH_reduce,act_on]

theorem act_one_zero (m : ℤ) : act p m 1 0 = 1 := by
  apply ext_classes p
  intro d x
  rw [act_on,gradedCap_one_apply_zero,inCH_cast]
  rfl

theorem act_vanish (m : ℤ) (a : Series p) (i : ℕ) (h : ∀ d, a d i = 0) :
    act p m a i = 0 := by
  apply ext_classes p
  intro d x
  rw [act_on,h,AddMonoidHom.zero_apply,map_zero,AddMonoidHom.zero_apply]

/-- Stacks の畳み込みを、H4 の各係数での作用の合成和に送る。 -/
theorem act_mul (m : ℤ) (a b : Series p) (i : ℕ) :
    act p m (a * b) i = ∑ j ∈ Finset.range (i+1), act p m a (i-j) * act p m b j := by
  apply ext_classes p
  intro d x
  rw [act_on,gradedCap_mul_apply,map_sum,AddMonoidHom.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [convolveTerm_of_le a b d (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),capTo_def,
    inCH_cast,mul_eval,act_on,act_on]

theorem inverse_coeff (m : ℤ) (a : Series p) (h : ∀ d, a d 0 = (1 : Series p) d 0)
    (i : ℕ) :
    (∑ j ∈ Finset.range (i+1), act p m a (i-j) * act p m (gradedRightInv a) j) =
      if i = 0 then 1 else 0 := by
  rw [← act_mul,mul_gradedRightInv h]
  split
  · subst i; exact act_one_zero p m
  · rename_i hi; exact act_vanish p m _ _ (gradedCap_one_of_ne hi)

def shift (m r : ℤ) (f : ∀ d, group p d →+ group q (d-r)) : CH X m →+ CH Y m :=
  assemble p (fun d => (inCH q m _).comp (f d)) m (multiple_zero m)

theorem shift_on (m r : ℤ) (f : ∀ d, group p d →+ group q (d-r)) (d : ℤ) (x : group p d) :
    shift p q m r f (inCH p m d x) = inCH q m _ (f d x) :=
  assemble_apply p (fun e => (inCH q m _).comp (f e)) m (multiple_zero m) d x

theorem natural (m r : ℤ) (f : ∀ d, group p d →+ group q (d-r)) (a : Series p) (b : Series q)
    (h : GradedCapFamily.Intertwines r f a b) (i : ℕ) :
    (shift p q m r f).comp (act p m a i) = (act q m b i).comp (shift p q m r f) := by
  apply ext_classes p
  intro d x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,act_on,shift_on,shift_on,act_on,h,inCH_cast]

theorem natural_inverse (m r : ℤ) (f : ∀ d, group p d →+ group q (d-r))
    (a : Series p) (b : Series q) (h : GradedCapFamily.Intertwines r f a b) (i : ℕ) :
    (shift p q m r f).comp (act p m (gradedRightInv a) i) =
      (act q m (gradedRightInv b) i).comp (shift p q m r f) :=
  natural p q m r f _ _ h.gradedRightInv i

#print axioms act_mul
#print axioms act_reduce
#print axioms inverse_coeff
#print axioms natural_inverse
end

/- ## 直線束の Chern 作用と射影公式

Stacks の次元別 Chow 群に H4 の局所長による第一 Chern 作用を入れる。
任意の係数で元の作用と一致し、固有順像に関する射影公式を満たす。
-/
section
open Work.T04 Work.T06
variable [Infinite k] {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
    [AlgebraicGeometry.IsNoetherian X] (qp : QuasiProjective p)

def line (L : H4.Generic.Cycles.Frames X) : Series p := fun d i =>
  if i = 1 then
    (component p (d - (i : ℤ))).comp ((Work.T04.first L 0 qp).comp (inCH p 0 d))
  else (1 : Series p) d i

theorem line_zero (L : H4.Generic.Cycles.Frames X) (d : ℤ) :
    line qp L d 0 = (1 : Series p) d 0 := by simp [line]

theorem line_first (L : H4.Generic.Cycles.Frames X) (m : ℤ) :
    act p m (line qp L) 1 = Work.T04.first L m qp := by
  apply ext_prime
  intro x
  let d := dim p x
  let b : cg p (d-1) := (cycles (fieldBase k) p _).symm
    ⟨L.frameCycle x,fun y hy => by
      have h : y ⋖ x := by_contra fun e => hy (L.frameAway e)
      change dim p y = dim p x - 1
      rw [dim_step p h,add_sub_cancel_right]⟩
  have he (n : ℤ) : inCH p n (d-1) (QuotientAddGroup.mk b) = L.firstPrime n x := by
    rw [inCH_mk,show finiteCycles X b.val = L.frameCycle x from (finiteCycles X).apply_symm_apply _]
    rfl
  rw [Work.T04.first_prime,← inCH_point p m,act_on]
  change inCH p m (d-1) (component p (d-1) (Work.T04.first L 0 qp
    (inCH p 0 _ (QuotientAddGroup.mk (point p x))))) = _
  rw [inCH_point,Work.T04.first_prime,← he 0,component_self,he]

theorem line_higher (L : H4.Generic.Cycles.Frames X) (m : ℤ) {i : ℕ} (hi : 1 < i) :
    act p m (line qp L) i = 0 := by
  apply act_vanish
  intro d
  simp only [line,if_neg (ne_of_gt hi)]
  exact gradedCap_one_of_ne (by omega) d

theorem line_projection (B : Source p) (m : ℤ) (l : Line X) (z : CH B.Y m) :
    letI := source_noetherian p B
    properPush B.f (Work.T03.descend p B) m
        (act (B.f ≫ₘ p) m (line B.qp (frames (l.pull B.f))) 1 z) =
      act p m (line qp (frames l)) 1 (properPush B.f (Work.T03.descend p B) m z) := by
  have := source_noetherian p B
  rw [line_first,line_first]
  exact Work.T06.projection qp B (Work.T03.principal_norm p B.f) _ m l z

private theorem trim_zero {R : Type} [Ring R] (a : R) : 0 + a + 0 = a := by
  rw [add_zero,zero_add]

private theorem swap_zero {R : Type} [Ring R] (a b : R) : 0 + a + b = b + a := by
  rw [zero_add,add_comm]

theorem product_two (L M : H4.Generic.Cycles.Frames X) (m : ℤ) :
    act p m (line qp L * line qp M) 2 = Work.T04.first L m qp * Work.T04.first M m qp := by
  rw [act_mul,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [Nat.sub_zero,show 2 - 1 = (1 : ℕ) by decide,line_higher qp L m (by decide : 1 < 2),
    line_higher qp M m (by decide : 1 < 2),zero_mul,mul_zero,line_first]
  exact trim_zero (Work.T04.first L m qp * Work.T04.first M m qp)

#print axioms line_first
#print axioms line_projection
#print axioms product_two
end

/- ## Stacks の逆級数と H4 の六次打切り

積の向きは合成の順序を保つ。自己準同型の交換は仮定しない。
-/
section
open PowerSeries
variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [CompactSpace X]

def PS (m : ℤ) (a : Series p) : PowerSeries (AddMonoid.End (CH X m)) :=
  PowerSeries.mk (act p m a)

theorem ps_one (m : ℤ) : PS p m 1 = 1 := by
  ext1 i
  rw [PS,coeff_mk,coeff_one]
  split
  · subst i; exact act_one_zero p m
  · rename_i hi; exact act_vanish p m _ i (gradedCap_one_of_ne hi)

theorem ps_mul (m : ℤ) (a b : Series p) : PS p m (a*b) = PS p m a * PS p m b := by
  ext1 i
  rw [PS,coeff_mk,act_mul,coeff_mul,← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap_prod_mk,PS,coeff_mk]

/-- 定数項を 1 に固定し、七次以降は参照しない。 -/
def six (a : Series p) : Series p := fun d i =>
  if i = 0 then (1 : Series p) d i else if i ≤ 6 then a d i else 0

theorem ps_six (m : ℤ) (a : Series p) :
    PS p m (six p a) = Todd.totalSix (act p m a) := by
  ext1 i
  rw [PS,Todd.totalSix,coeff_mk,coeff_mk]
  by_cases h : i = 0
  · subst i
    rw [if_pos rfl,← act_one_zero p m]
    apply ext_classes p
    intro d x
    rw [act_on,act_on]
    rfl
  rw [if_neg h]
  split
  · rename_i hi
    apply ext_classes p
    intro d x
    rw [act_on,act_on,six,if_neg h,if_pos hi]
  · rename_i hi
    exact act_vanish p m _ _ (fun _ => by rw [six,if_neg h,if_neg hi])

private theorem inverse_unique {R : Type} [Ring R] (b : ℕ → R) (a : PowerSeries R)
    (h : Todd.totalSix b * a = 1) : a = (Todd.totalSix b).invOfUnit 1 := by
  calc
    _ = (Todd.totalSix b).invOfUnit 1 * Todd.totalSix b * a := by
      rw [invOfUnit_mul _ _ (Todd.total_constant b),one_mul]
    _ = _ := by rw [mul_assoc,h,mul_one]

theorem ps_inverse (m : ℤ) (b : Series p) :
    PS p m (gradedRightInv (six p b)) = (Todd.totalSix (act p m b)).invOfUnit 1 := by
  have h : ∀ d, six p b d 0 = (1 : Series p) d 0 := fun _ => rfl
  have he : Todd.totalSix (act p m b) * PS p m (gradedRightInv (six p b)) = 1 := by
    rw [← ps_six,← ps_mul,mul_gradedRightInv h,ps_one]
  exact inverse_unique _ _ he

/-- A4 の仮想接束の作用は法 8 を含む全係数で Stacks の積と逆に一致する。 -/
theorem virtual (m : ℤ) (a b : Series p) (i : ℕ) :
    act p m (six p a * gradedRightInv (six p b)) i =
      Todd.virtual (act p m a) (act p m b) i := by
  rw [Todd.virtual,Todd.virtualSeries,← ps_six,← ps_inverse,← ps_mul,PS,coeff_mk]

theorem quotient (b : Series p) (i : ℕ) :
    act p 0 (gradedRightInv (six p b)) i = Diagonal.quotientChern (act p 0 b) i := by
  have h := congrArg (coeff i) (ps_inverse p 0 b)
  rw [PS,coeff_mk] at h
  exact h

#print axioms virtual
#print axioms quotient
end

/- ## 射影束公式の単射性と係数還元

AxiomMath/Stacks, ProjectiveBundleFormula/Injective.lean, f8e70c5 (Apache 2.0).
https://github.com/AxiomMath/Stacks/blob/f8e70c5dd04bfabcb423d5e325461f527c85a5d6/StacksFrontier/AlgebraicGeometry/Chow/ProjectiveBundleFormula/Injective.lean
Adapted the descending argument to H4's total Chow groups and arbitrary coefficients.
See ../Integration/LICENSE-Apache-2.0.

ファイバー上の旗の最後で剰余次数が 1 になるため、旗そのものから
次元を回収できる。射影空間の別の開チャートは仮定しない。
-/
section
open Work.T06

theorem triangular {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (r : A →+ B) (s : B →+ A) (H : AddMonoid.End B) (n : ℕ)
    (lo : ∀ j : ℕ, j < n → ∀ x, s ((H^j) (r x)) = 0)
    (top : ∀ x, s ((H^n) (r x)) = x) :
    Function.Injective (fun a : Fin (n+1) → A => ∑ i, (H^i.val) (r (a i))) := by
  intro a b h
  have hz : ∑ i, (H^i.val) (r ((a-b) i)) = 0 := by
    simp only [Pi.sub_apply,map_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  suffices ∀ i, (a-b) i = 0 from sub_eq_zero.mp (funext this)
  let β := a-b
  have step (i : Fin (n+1)) (above : ∀ j : Fin (n+1), i.val < j.val → β j = 0) :
      β i = 0 := by
    have t := congrArg (s.comp (H^(n-i.val))) hz
    rw [map_sum,map_zero,Finset.sum_eq_single i] at t
    · rw [AddMonoidHom.comp_apply,← mul_eval,← pow_add,
        Nat.sub_add_cancel (by omega),top] at t
      exact t
    · intro j _ hj
      rw [AddMonoidHom.comp_apply,← mul_eval,← pow_add]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with lt|gt
      · exact lo _ (by omega) _
      · rw [show (a-b) j = 0 from above _ gt,map_zero,map_zero,map_zero]
    · simp
  have all (d : ℕ) : ∀ i : Fin (n+1), n-d ≤ i.val → β i = 0 := by
    induction d with
    | zero => exact fun i hi => step i fun j hj => by omega
    | succ d ih => exact fun i hi => step i fun j hj => ih j (by omega)
  exact fun i => all n i (by omega)

variable {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] (B : Source p)
    [Smooth B.f] [GeometricallyIntegral B.f] (h : Line B.Y)

omit [GeometricallyIntegral B.f] in
theorem flag_height (n : ℕ) (x : B.Y) (flag : FiberFlag B h n x) :
    Order.height x = Order.height (B.f x) + n := by
  induction n generalizing x with
  | zero =>
    change residueDegree B.f x = 1 at flag
    rw [Nat.cast_zero,add_zero,ResidueHeight.height_image p B.f x (by rw [flag]; decide)]
  | succ n ih =>
    obtain ⟨_,y,hy,_,_,e,_,_,tail⟩ := flag
    rw [← Work.T03.step_at (B.f ≫ₘ p) x y hy,ih y tail,e,Nat.cast_succ,add_assoc]

variable [Infinite k] [IsLocallyNoetherian X]

def hyper (m : ℤ) : AddMonoid.End (CH B.Y m) :=
  letI := source_noetherian p B
  act (B.f ≫ₘ p) m (line B.qp (frames h)) 1

omit [GeometricallyIntegral B.f] [IsLocallyNoetherian X] in
theorem hyper_eq (m : ℤ) : hyper B h m = c₁ B m h := by
  have := source_noetherian p B
  exact line_first B.qp (frames h) m

omit [GeometricallyIntegral B.f] [IsLocallyNoetherian X] in
theorem power_reduce (m : ℤ) (j : ℕ) (x : B.Y) :
    (hyper B h m ^ j) (prime m x) = reduce m ((hyper B h 0 ^ j) (prime 0 x)) := by
  have := source_noetherian p B
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_eval,mul_eval,ih]
    exact (act_reduce (B.f ≫ₘ p) m (line B.qp (frames h)) 1 _).symm

/-- 02TW の二つの結論を同時に、任意の係数で得る。 -/
theorem projection_formula (n : ℕ) (flags : ∀ x : X, FiberFlag B h n (Flag.liftPoint B.f x))
    (m : ℤ) (j : ℕ) (hj : j ≤ n) (z : CH X m) :
    properPush B.f (Work.T03.descend p B) m ((hyper B h m ^ j) (pullB B m z)) =
      if j = n then z else 0 := by
  have := source_noetherian p B
  let a := Work.T03.descend p B
  let r := (properPush B.f a m).comp ((hyper B h m ^ j).comp (pullB B m))
  suffices r = (if j = n then AddMonoidHom.id _ else 0) by
    change r z = _
    rw [this]; split <;> rfl
  apply ext_prime
  intro x
  let t := Flag.liftPoint B.f x
  have ht := flag_height B h n t (flags x)
  change properPush B.f a m ((hyper B h m ^ j) (flatPull B.f m (prime m x))) = _
  rw [flatPull_prime,power_reduce,properPush_reduce,hyper_eq]
  rcases hj.eq_or_lt with rfl|lt
  · rw [if_pos rfl,flag_degree B h a _ _ (flags x) ht,Flag.projection]
    rfl
  · have fin : Order.height (B.f t) ≠ ⊤ := by rw [ResidueHeight.tr_point p]; simp
    have drop : Order.height (B.f t) + j < Order.height t := by
      rw [ht]
      exact (WithTop.add_lt_add_iff_left fin).mpr (by exact_mod_cast lt)
    rw [if_neg lt.ne,drop_power B a h j _ drop,map_zero]; rfl

theorem bundle_injective (n : ℕ) (flags : ∀ x : X, FiberFlag B h n (Flag.liftPoint B.f x))
    (m : ℤ) :
    Function.Injective (fun a : Fin (n+1) → CH X m =>
      ∑ i : Fin (n+1), (hyper B h m ^ i.val) (pullB B m (a i))) := by
  apply triangular (pullB B m) (properPush B.f (Work.T03.descend p B) m) (hyper B h m) n
  · intro j hj x
    rw [projection_formula B h n flags m j hj.le,if_neg hj.ne]
  · intro x
    rw [projection_formula B h n flags m n le_rfl,if_pos rfl]

#print axioms projection_formula
#print axioms bundle_injective
end

/- ## 標準射影空間ではファイバー上の旗を別途仮定しない -/
section
open H4.Work.T04.Hyperplane H4.LM.ProjectiveBaseChange H4.LM.Segre
variable (K : Type) [Field K] [Infinite K] (n : ℕ)

def standard (m : ℤ) :=
  act (projectiveMap K n) m
    (line (H4.Work.FlagProbe.Plane.qp K n) (bundle (𝟙 (projectiveSpace K n)))) 1

theorem standard_power (m : ℤ) (j : ℕ) (hj : j ≤ n) :
    (standard K n m ^ j) (prime m (H4.Work.FlagProbe.Plane.eta K n)) =
      prime m (H4.Work.FlagProbe.Plane.face K n j) := by
  have e (r : ℕ) (x : CH (projectiveSpace K n) 0) :
      (standard K n m ^ r) (reduce m x) = reduce m ((standard K n 0 ^ r) x) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ',pow_succ',mul_eval,mul_eval,ih]
      exact (act_reduce (projectiveMap K n) m _ _ _).symm
  change (standard K n m ^ j) (reduce m (prime 0 (H4.Work.FlagProbe.Plane.eta K n))) = _
  rw [e]
  have h : (standard K n 0 ^ j) (prime 0 (H4.Work.FlagProbe.Plane.eta K n)) =
      prime 0 (H4.Work.FlagProbe.Plane.face K n j) := by
    rw [standard,line_first]
    exact H4.Work.FlagProbe.Plane.power K n j hj
  rw [h]
  rfl

theorem standard_projection (m : ℤ) (j : ℕ) (hj : j ≤ n) (x : CH (Spec (.of K)) m) :
    properPush (projectiveMap K n) (Work.T03.criterion (𝟙 _) (projectiveMap K n)) m
      ((standard K n m ^ j) (Work.T04.flatCH (projectiveMap K n) m x)) =
        if j = n then x else 0 := by
  let f := projectiveMap K n
  let s := properPush f (Work.T03.criterion (𝟙 _) f) m
  let r := s.comp ((standard K n m ^ j).comp (Work.T04.flatCH f m))
  suffices r = (if j = n then AddMonoidHom.id _ else 0) by
    change r x = _
    rw [this]; split <;> rfl
  apply ext_prime
  intro t
  have e : Flag.liftPoint f t = H4.Work.FlagProbe.Plane.eta K n :=
    (Specializes.antisymm ((Flag.le_lift f (genericPoint _) t).mpr
      (le_of_eq (Subsingleton.elim _ _))) (genericPoint_specializes _)).eq
  change s ((standard K n m ^ j) (Work.T04.flatCH f m (prime m t))) = _
  rw [Work.T04.flat_prime,e,standard_power _ _ _ _ hj]
  let y := H4.Work.FlagProbe.Plane.face K n j
  have v : s (prime m y) = (residueDegree f y : ℤ) • prime m (f y) := properPush_single _ _ _ _
  rw [v,Subsingleton.elim (f y) t]
  unfold f y
  rw [H4.Work.FlagProbe.Plane.face_degree K n j hj]
  split <;> simp

theorem standard_injective (m : ℤ) :
    Function.Injective (fun a : Fin (n+1) → CH (Spec (.of K)) m =>
      ∑ i : Fin (n+1), (standard K n m ^ i.val) (Work.T04.flatCH (projectiveMap K n) m (a i))) := by
  apply triangular (Work.T04.flatCH (projectiveMap K n) m)
    (properPush (projectiveMap K n) (Work.T03.criterion (𝟙 _) (projectiveMap K n)) m)
    (standard K n m) n
  · intro j hj x
    rw [standard_projection K n m j hj.le,if_neg hj.ne]
  · intro x
    rw [standard_projection K n m n le_rfl,if_pos rfl]

#print axioms standard_projection
#print axioms standard_injective
end

/- ## Whitney の直線因子、係数還元と階数六の Segre 公式 -/
section
open Work.T06
variable [Infinite k] {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p]
    [QuasiCompact p] [AlgebraicGeometry.IsNoetherian X] (qp : QuasiProjective p)

theorem line_identity (L : H4.Generic.Cycles.Frames X) (m : ℤ) : act p m (line qp L) 0 = 1 := by
  rw [← act_one_zero p m]
  apply ext_classes p
  intro d x
  rw [act_on,act_on,line_zero]

/-- 直線因子の左からの積は、非可換な自己準同型に対してもこの順序で成立。 -/
theorem whitney_line (L : H4.Generic.Cycles.Frames X) (a : Series p)
    (ha : ∀ d, a d 0 = (1 : Series p) d 0) (m : ℤ) (i : ℕ) :
    act p m (line qp L * a) i = addLine (act p m a) (Work.T04.first L m qp) i := by
  rw [act_mul]
  cases i with
  | zero =>
    rw [Finset.sum_range_one,Nat.sub_zero,line_identity,one_mul,addLine,← act_one_zero p m]
    apply ext_classes p
    intro d x
    rw [act_on,act_on,ha]
  | succ i =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.sub_self,line_identity,one_mul,
      show i + 1 - i = 1 by omega,line_first,addLine]
    rw [Finset.sum_eq_zero]
    · exact swap_zero (Work.T04.first L m qp * act p m a i) (act p m a (i+1))
    intro j hj
    have := Finset.mem_range.mp hj
    rw [line_higher qp L m (by omega : 1 < i.succ - j),zero_mul]

/-- 六次までの Chern 作用を Stacks から与えると、整数の六次関係が全冪を決める。 -/
theorem segre_six (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]
    (h : Line B.Y) (a : Series p)
    (flags : ∀ x : X, FiberFlag B h 5 (Flag.liftPoint B.f x))
    (euler : EulerSix B h (act p 0 a)) (m : ℤ) (i : ℕ) (z : CH X m) :
    properPush B.f (Work.T03.descend p B) m ((hyper B h m ^ (5+i)) (pullB B m z)) =
      act p m (gradedRightInv (six p a)) i z := by
  have := source_noetherian p B
  let d := Work.T03.descend p B
  have proj : ProjectiveRelation (act p 0 a) (pullB B 0)
      (properPush B.f d 0) (hyper B h 0) := by
    refine ⟨fun j hj x => ?_,fun x => ?_,?_⟩
    · rw [projection_formula B h 5 flags 0 j hj.le,if_neg hj.ne]
    · rw [projection_formula B h 5 flags 0 5 le_rfl,if_pos rfl]
    · rw [hyper_eq]
      exact euler
  suffices (properPush B.f d m).comp ((hyper B h m ^ (5+i)).comp (pullB B m)) =
      act p m (gradedRightInv (six p a)) i from DFunLike.congr_fun this z
  apply ext_prime
  intro x
  have hi := Work.T06.segre _ _ _ _ proj i (prime 0 x)
  rw [← quotient] at hi
  change properPush B.f d 0 ((hyper B h 0 ^ (5+i)) (flatPull B.f 0 (prime 0 x))) = _ at hi
  rw [flatPull_prime] at hi
  change properPush B.f d m ((hyper B h m ^ (5+i)) (flatPull B.f m (prime m x))) = _
  rw [flatPull_prime,power_reduce,properPush_reduce,hi,act_reduce]
  rfl

#print axioms whitney_line
#print axioms segre_six
end

/- ## A4 と補正順像の入口に次数別の作用を渡す -/
section
open H4.LM.Truncated Work.T06
variable [Infinite k] [IsIntegral X] {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p]
    [QuasiCompact p] [CompactSpace X]

omit [Infinite k] [IsIntegral X] [QuasiCompact p] [CompactSpace X] in
theorem projections (W : Source p) : ProjectionNorm (W.f ≫ₘ p) :=
  Work.T03.projection_norm (W.f ≫ₘ p)

def chernData (M : Models p) : ChernData p :=
  Work.T06.data M projections (fun W => Work.T03.norm_formula p W.f) (Work.T03.curve_degree p)

def corrected_operators [CharZero k] [IsLocallyNoetherian X] (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]
    (M : Models p) (h : Line B.Y) (a : Series p) (chart : ChartFive B)
    (flags : ∀ x : X, FiberFlag B h 5 (Flag.liftPoint B.f x))
    (euler : EulerSix B h (act p 0 a))
    (cuts : CutWhitney projections M) (bundle : BundleWhitney B M projections) :
    Operators (chernData M).terms (act p 0 (gradedRightInv (six p a))) := by
  rw [show act p 0 (gradedRightInv (six p a)) = Diagonal.quotientChern (act p 0 a) from
    funext (quotient p a)]
  exact Work.T06.from_geometry B M projections (fun W => Work.T03.norm_formula p W.f)
    (Work.T03.curve_degree p) h (act p 0 a) chart flags euler cuts bundle

#print axioms corrected_operators
end

end H4.Stacks433.A3
end
