import H4CorrectedDegree
import H4FormalTwist

/-!
# 補正 Chern 類の積から加法的な特殊化を作る

直線束のテンソル積の式は仮定しない。通常の c₁ の加法性に
Kaplansky.Twist.coordinate と fourth を適用し、誤差の三つの単項式を
それぞれ M の一段上から v 倍したものとして処理する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM.Corrected
open _root_.Kaplansky.Twist
variable {K : Type} [Field K] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of K)}
    {A : Type*} [AddCommGroup A] [Module (ZMod 8) A] {C : Corrected p A}
    {d : ℤ}

/-- 一つの滑らかな始域上の計算。push は基底への補正順像の次数成分。 -/
structure Chart (C : Corrected p A) (W : Source p) where
  R : Type
  [ring : CommRing R]
  u : R
  eight : (8 : R) = 0
  cube : u ^ 3 = 0
  c : Line W.Y → R
  tensor : ∀ a b, c (Line.tensor a b) = c a + c b
  push : ℤ → R →+ A
  shift : ∀ d z, push d (_root_.Kaplansky.Twist.v u * z) = C.v (push (d+3) z)
  closed : ∀ d (ls : List (Line W.Y)),
    push d (ls.map (fun a => f 4 u (c a))).prod ∈ C.M d
  unit : ∀ d, push d 1 = if codim W = d then C.gen W else 0

attribute [instance] Chart.ring
namespace Chart
variable {W : Source p} (T : Chart C W)

def first (a : Line W.Y) := f 4 T.u (T.c a)
def monomial (ls : List (Line W.Y)) := (ls.map T.first).prod

theorem cons (a : Line W.Y) (ls : List (Line W.Y)) :
    T.monomial (a :: ls) = T.first a * T.monomial ls := rfl

theorem perm {ls ls' : List (Line W.Y)} (h : ls.Perm ls') :
    T.monomial ls = T.monomial ls' := (h.map T.first).prod_eq

theorem tensor_first (a b : Line W.Y) :
    T.first (Line.tensor a b) = T.first a + T.first b +
      _root_.Kaplansky.Twist.v T.u * (-(2 * T.first a ^ 3 * T.first b +
        3 * T.first a ^ 2 * T.first b ^ 2 + 2 * T.first a * T.first b ^ 3)) := by
  unfold first
  rw [T.tensor]
  have h := coordinate T.eight 0 T.u (T.c a) (T.c b) T.cube
  change F 4 T.u (f 4 T.u (T.c a)) (f 4 T.u (T.c b)) = f 4 T.u (T.c a + T.c b) at h
  rw [← h,fourth]

theorem tensor_error (d : ℤ) (a b : Line W.Y) (ls : List (Line W.Y)) :
    T.push d (T.monomial (Line.tensor a b :: ls)) -
      (T.push d (T.monomial (a :: ls)) + T.push d (T.monomial (b :: ls))) ∈ C.multiples d := by
  let x := T.monomial (a :: a :: a :: b :: ls)
  let y := T.monomial (a :: a :: b :: b :: ls)
  let z := T.monomial (a :: b :: b :: b :: ls)
  have he : T.monomial (Line.tensor a b :: ls) =
      T.monomial (a :: ls) + T.monomial (b :: ls) +
      _root_.Kaplansky.Twist.v T.u * (-((2 : ℕ) • x + (3 : ℕ) • y + (2 : ℕ) • z)) := by
    simp only [x,y,z,cons,tensor_first,nsmul_eq_mul]
    ring
  rw [he,map_add,map_add,add_sub_cancel_left,T.shift]
  refine ⟨_,?_,rfl⟩
  rw [map_neg,map_add,map_add,map_nsmul,map_nsmul,map_nsmul]
  have hx : T.push (d+3) x ∈ C.M (d+3) := T.closed _ _
  have hy : T.push (d+3) y ∈ C.M (d+3) := T.closed _ _
  have hz : T.push (d+3) z ∈ C.M (d+3) := T.closed _ _
  exact neg_mem (add_mem (add_mem (nsmul_mem hx _) (nsmul_mem hy _)) (nsmul_mem hz _))
end Chart


/-- 直線束の積を始域で計算してから順像の次数成分を取る。 -/
def integral (T : ∀ W : Source p, Chart C W) (d : ℤ) (w : Decorated p) : A :=
  (T w.1).push d ((T w.1).monomial w.2)

/-- 順像の同型不変性、次元消滅、切断公式。Section は v で割る前の等式。 -/
structure Intersection (T : ∀ W : Source p, Chart C W) (d : ℤ) : Prop where
  iso : ∀ {a b : Decorated p}, Same p a b → integral T d a = integral T d b
  dim : ∀ {W : Source p} {ls : List (Line W.Y)},
    W.dim < ls.length ∨ Excess p W ls → integral T d ⟨W,ls⟩ = 0
  sect : ∀ {W : Source p} {l : Line W.Y} {ds : Pieces p W} (ls : List (Line W.Y)),
    Cut p W l ds → integral T d ⟨W,l :: ls⟩ =
      (ds.map (fun e => integral T d ⟨e.1,ls.map e.2⟩)).sum

namespace Intersection
variable {T : ∀ W : Source p, Chart C W} (H : Intersection T d)

def value (T : ∀ W : Source p, Chart C W) (d : ℤ) (w : (system p).Word) : A ⧸ C.multiples d :=
  QuotientAddGroup.mk' _ (integral T d w)

include H in
theorem additive : (system p).Additive (value T d) := by
  constructor
  · intro w w' h
    exact congrArg (QuotientAddGroup.mk' _) (H.iso h)
  · intro W ls ls' h
    have e : (T W).monomial ls = (T W).monomial ls' := (T W).perm h
    exact congrArg (QuotientAddGroup.mk' _) (congrArg ((T W).push d) e)
  · intro W ls h
    unfold value
    erw [H.dim (W := W) (ls := ls) h,map_zero]
  · intro W l ds ls h
    unfold value
    erw [H.sect (W := W) (l := l) (ds := ds) ls h,AddMonoidHom.map_list_sum,List.map_map]
    rfl
  · intro W a b ls
    have e := (QuotientAddGroup.eq_zero_iff (N := C.multiples d) _).mpr
      ((T W).tensor_error d a b ls)
    rw [QuotientAddGroup.mk_sub,QuotientAddGroup.mk_add,sub_eq_zero] at e
    exact e

include H in
def specialization : C.Specialization d where
  apply := (system p).lift (value T d) H.additive
  bare W := by
    rw [System.lift_gen]
    change QuotientAddGroup.mk ((T W).push d 1) = _
    rw [(T W).unit]

include H in
theorem formula {r : Resolution p} (bd : BoundaryFormula p r) (log : LogResolution p)
    (norm : ∀ W : Source p, NormFormula W.f) : C.Formula r d :=
  H.specialization.formula bd log norm

#print axioms additive
#print axioms formula
end Intersection

#print axioms Chart.tensor_error
end H4.LM.Corrected
end
