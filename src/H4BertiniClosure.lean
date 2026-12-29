import H4CorrectedChern
import H4Bertini

/-!
# Bertini の切断から補正 Chern 単項式の閉性を証明する

LevineMorel.System.bare_ext の切断による帰納法に v の冪についての帰納法を
加える。テンソル積公式で直線束の数が増える項には v が必ず一つ掛かる。
v³ = 0 により次元についての追加の消滅条件は不要。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM.Corrected
open _root_.Kaplansky.Twist
variable {K : Type} [Field K] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of K)}
    {A : Type*} [AddCommGroup A] [Module (ZMod 8) A] {C : Corrected p A}
set_option maxHeartbeats 1000000

/-- Chart.closed を入力にしない順像。 -/
structure Raw (C : Corrected p A) (W : Source p) where
  R : Type
  [ring : CommRing R]
  u : R
  eight : (8 : R) = 0
  cube : u ^ 3 = 0
  c : Line W.Y → R
  tensor : ∀ a b, c (Line.tensor a b) = c a + c b
  push : ℤ → R →+ A
  shift : ∀ d z, push d (_root_.Kaplansky.Twist.v u * z) = C.v (push (d+3) z)
  unit : ∀ d, push d 1 = if codim W = d then C.gen W else 0

attribute [instance] Raw.ring
namespace Raw
variable {W : Source p} (T : Raw C W)

def first (l : Line W.Y) := f 4 T.u (T.c l)
def product (ls : List (Line W.Y)) := (ls.map T.first).prod
def act (d : ℤ) (ls : List (Line W.Y)) := T.push d (T.product ls)

theorem tensor_act (d : ℤ) (a b : Line W.Y) (ls : List (Line W.Y)) :
    T.act d (Line.tensor a b :: ls) =
      T.act d (a :: ls) + T.act d (b :: ls) +
      C.v (-((2 : ℕ) • T.act (d+3) (a :: a :: a :: b :: ls) +
             (3 : ℕ) • T.act (d+3) (a :: a :: b :: b :: ls) +
             (2 : ℕ) • T.act (d+3) (a :: b :: b :: b :: ls))) := by
  have e := coordinate T.eight 0 T.u (T.c a) (T.c b) T.cube
  change F 4 T.u (T.first a) (T.first b) = f 4 T.u (T.c a + T.c b) at e
  rw [← T.tensor,fourth] at e
  let x := T.product (a :: a :: a :: b :: ls)
  let y := T.product (a :: a :: b :: b :: ls)
  let z := T.product (a :: b :: b :: b :: ls)
  have he : T.product (Line.tensor a b :: ls) =
      T.product (a :: ls) + T.product (b :: ls) +
      _root_.Kaplansky.Twist.v T.u * (-((2 : ℕ) • x + (3 : ℕ) • y + (2 : ℕ) • z)) := by
    have he' : T.first (Line.tensor a b) = _ := e.symm
    simp only [x,y,z,product,List.map_cons,List.prod_cons,he',nsmul_eq_mul]
    ring
  unfold act
  rw [he,map_add,map_add,T.shift,map_neg,map_add,map_add,map_nsmul,map_nsmul,map_nsmul]

variable (D : ∀ W : Source p, Raw C W)

def Sections : Prop := ∀ (d : ℤ) {W : Source p} {l : Line W.Y} {ds : Pieces p W}
    (ls : List (Line W.Y)), Cut p W l ds → (D W).act d (l :: ls) =
      (ds.map fun e => (D e.1).act d (ls.map e.2)).sum

variable [CharZero K] (sec : Sections D)
include sec

private theorem weighted (d : ℤ) (i j : ℕ) (h : i+j = 3) (W : Source p)
    (ls : List (Line W.Y)) :
    (C.v ^ j) ((D W).act (d+3*j) ls) ∈ C.M d := by
  induction i generalizing j W ls with
  | zero =>
    have hj : j = 3 := by omega
    rw [hj,C.cube]
    exact (C.M d).zero_mem
  | succ i step =>
    suffices ∀ n : ℕ, ∀ (Y : Source p) (t : List (Line Y.Y)), t.length = n →
        (C.v ^ j) ((D Y).act (d+3*j) t) ∈ C.M d from this _ W ls rfl
    intro n
    induction n with
    | zero =>
      intro Y t ht
      rw [List.length_eq_zero_iff.mp ht]
      change (C.v ^ j) ((D Y).push _ 1) ∈ _
      rw [(D Y).unit]
      split
      · rename_i hy
        exact Submodule.subset_span ⟨Y,j,by omega,hy,rfl⟩
      · rw [map_zero]; exact (C.M d).zero_mem
    | succ n ih =>
      intro Y t ht
      cases t with
      | nil => simp at ht
      | cons l t =>
        have cuts (b : Line Y.Y) (ds : Pieces p Y) (e : Cut p Y b ds) :
            (C.v ^ j) ((D Y).act (d+3*j) (b :: t)) ∈ C.M d := by
          rw [sec _ t e]
          clear e
          induction ds with
          | nil => simp
          | cons a ds hall =>
            rw [List.map_cons,List.sum_cons,map_add]
            exact add_mem (ih _ _ (by simpa using ht)) hall
        have bert : ∃ (a : Line Y.Y) (ds es : Pieces p Y),
            Cut p Y (Line.tensor l a) ds ∧ Cut p Y a es := bertini p Y l
        obtain ⟨a,ds,es,hla,ha⟩ := bert
        have he := cuts (Line.tensor l a) ds hla
        erw [(D Y).tensor_act _ l a t,map_add,map_add] at he
        have high (s : List (Line Y.Y)) :
            (C.v ^ j) (C.v ((D Y).act (d + 3*j + 3) s)) ∈ C.M d := by
          have e := step (j+1) (by omega) Y s
          rw [pow_succ,Module.End.mul_apply,show d+3*((j+1 : ℕ) : ℤ) = d+3*j+3 by omega] at e
          exact e
        simp only [map_neg,map_add,map_nsmul] at he
        have err := neg_mem (add_mem (add_mem
          (nsmul_mem (high (l :: l :: l :: a :: t)) 2)
          (nsmul_mem (high (l :: l :: a :: a :: t)) 3))
          (nsmul_mem (high (l :: a :: a :: a :: t)) 2))
        have e := sub_mem (sub_mem he err) (cuts a es ha)
        simpa only [add_sub_cancel_right] using e

theorem closed (W : Source p) (d : ℤ) (ls : List (Line W.Y)) : (D W).act d ls ∈ C.M d := by
  simpa using weighted D sec d 3 0 rfl W ls

def chart (W : Source p) : Chart C W where
  R := (D W).R
  u := (D W).u
  eight := (D W).eight
  cube := (D W).cube
  c := (D W).c
  tensor := (D W).tensor
  push := (D W).push
  shift := (D W).shift
  unit := (D W).unit
  closed := closed D sec W

def eval (d : ℤ) (w : Decorated p) := (D w.1).act d w.2

/-- 切断公式は全次数、同型と次元の条件は指定次数だけ。 -/
theorem intersection (d : ℤ)
    (iso : ∀ {a b : Decorated p}, Same p a b → eval D d a = eval D d b)
    (dim : ∀ {W : Source p} {ls : List (Line W.Y)},
      W.dim < ls.length ∨ Excess p W ls → eval D d ⟨W,ls⟩ = 0) :
    Intersection (chart D sec) d where
  iso := iso
  dim := dim
  sect := sec d

#print axioms intersection
#print axioms closed
#print axioms chart
end Raw
end H4.LM.Corrected
end
