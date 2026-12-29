import H4TwoFirst
import H4TwoSecond
import H4Work09SplitWhitney

/-! # 一次・二次補正の計算

任意の可換環で、根を一つずつ追加しながら H(x)H(y) の一次・二次係数の和を計算する。
Newton 恒等式の分母 2 を消去する操作を必要としない。
-/
noncomputable section
open H4.Generic.Cycles H4.Work.T09.GrNumbers H4.Work.T09.Seed H4.CommonField.Eighth
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option maxRecDepth 4096
variable {R : Type*} [CommRing R]

/-- Chern 多項式に 1 + xz を掛ける。定数項を常に 1 とした場合。 -/
def addRoot (x : R) (q : ℕ → R) : ℕ → R
  | 0 => 1
  | 1 => q 1 + x
  | n + 2 => q (n+2) + x * q (n+1)

def rootClasses : List R → ℕ → R
  | [] => fun i => if i = 0 then 1 else 0
  | x :: xs => addRoot x (rootClasses xs)

/-- H(x)H(y) の t² の係数。 -/
def pairCoeff (x y : R) : R := x^4*y^4 + 4*(x^7*y+x*y^7)

theorem pairCoeff_self (h8 : (8 : R) = 0) (c : R) : pairCoeff c c = c^8 := by
  unfold pairCoeff
  linear_combination c^8 * h8

/-- 根の重複を許し、異なる添字の各対を一回だけ足す。 -/
def rootPairs (p : R → R → R) : List R → R
  | [] => 0
  | x :: xs => rootPairs p xs + (xs.map (p x)).sum

private def fourth (q : ℕ → R) : R :=
  q 1^4 - 4*q 1^2*q 2 + 4*q 1*q 3 + 2*q 2^2 - 4*q 4

def firstPair (x y : R) : R := x^4*y + x*y^4

def firstNewton (q : ℕ → R) : R :=
  q 1^3*q 2 - 3*q 1*q 2^2 - q 1^2*q 3 + 5*q 2*q 3 + q 1*q 4 - 5*q 5

private theorem first_sum (x : R) (xs : List R) :
    (xs.map (firstPair x)).sum = x^4 * rootClasses xs 1 + x * fourth (rootClasses xs) := by
  induction xs with
  | nil => simp [rootClasses,fourth]
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons,ih,rootClasses]
    simp only [firstPair,fourth,addRoot]
    ring

private theorem first_add_root (x : R) (q : ℕ → R) :
    firstNewton (addRoot x q) = firstNewton q + (x^4 * q 1 + x * fourth q) := by
  simp only [firstNewton,fourth,addRoot]
  ring

theorem firstNewton_eq_pairs (xs : List R) :
    firstNewton (rootClasses xs) = rootPairs firstPair xs := by
  induction xs with
  | nil => simp [firstNewton,rootClasses,rootPairs]
  | cons x xs ih => rw [rootClasses,first_add_root,ih,rootPairs,first_sum]

private def seventh (q : ℕ → R) : R :=
  q 1^7 - 7*q 1^5*q 2 + 7*q 1^4*q 3 + 14*q 1^3*q 2^2 - 7*q 1^3*q 4
    - 21*q 1^2*q 2*q 3 + 7*q 1^2*q 5 - 7*q 1*q 2^3 + 14*q 1*q 2*q 4
    + 7*q 1*q 3^2 - 7*q 1*q 6 + 7*q 2^2*q 3 - 7*q 2*q 5 - 7*q 3*q 4 + 7*q 7

private theorem pair_sum (x : R) (xs : List R) :
    (xs.map (pairCoeff x)).sum = x^4 * fourth (rootClasses xs) +
      4 * (x^7 * rootClasses xs 1 + x * seventh (rootClasses xs)) := by
  induction xs with
  | nil => simp [rootClasses,fourth,seventh]
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons,ih,rootClasses]
    simp only [pairCoeff,fourth,seventh,addRoot]
    ring

def wordValue (q : ℕ → R) (l : List ℕ) : R := (l.map fun i => q (i+1)).prod

def newtonQ (q : ℕ → R) : R :=
  (secondTerms.map fun t => (t.1 : R) * wordValue q t.2).sum + 36 * q 8

private theorem newton_add_root (x : R) (q : ℕ → R) :
    newtonQ (addRoot x q) = newtonQ q + (x^4 * fourth q + 4*(x^7 * q 1 + x * seventh q)) := by
  simp only [newtonQ,secondTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    wordValue,List.prod_cons,List.prod_nil,Int.cast_neg,Int.cast_ofNat,addRoot,fourth,seventh]
  ring

theorem newtonQ_eq_pairs (xs : List R) : newtonQ (rootClasses xs) = rootPairs pairCoeff xs := by
  induction xs with
  | nil => simp [newtonQ,secondTerms,wordValue,rootClasses,rootPairs]
  | cons x xs ih => rw [rootClasses,newton_add_root,ih,rootPairs,pair_sum]

variable {U : ℕ → AddMonoid.End G}

/-- 一次補正を 5 次の積で評価する。 -/
theorem firstQ_roots (f : G →+ R) (xs : List R)
    (h : ∀ l : List ℕ, l.sum + l.length = 5 →
      f (listWord U l) = wordValue (rootClasses xs) l) :
    f (firstQ U) = rootPairs firstPair xs := by
  change f (listWord U [0,0,0,1] - (3 : ℤ) • listWord U [0,1,1] - listWord U [0,0,2] +
    (5 : ℤ) • listWord U [1,2] + listWord U [0,3] - (5 : ℤ) • listWord U [4]) = _
  rw [← firstNewton_eq_pairs]
  simp only [map_sub,map_add,map_zsmul,zsmul_eq_mul,Int.cast_ofNat,
    h [0,0,0,1] (by decide),h [0,1,1] (by decide),h [0,0,2] (by decide),
    h [1,2] (by decide),h [0,3] (by decide),h [4] (by decide)]
  simp only [wordValue,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,firstNewton]
  ring

theorem firstSquare_roots (f : G →+ R) (c : R) (h : f (grWord U 7) = c^5) :
    f (firstSquare U) = firstPair c c := by
  rw [firstSquare,map_zsmul,zsmul_eq_mul,Int.cast_ofNat,h,firstPair]
  ring

/-- 分裂後、次数 8 の積を根の基本対称式で評価すれば第二補正が得られる。 -/
theorem secondQ_roots (f : G →+ R) (xs : List R)
    (h : ∀ l : List ℕ, l.sum + l.length = 8 →
      f (listWord U l) = wordValue (rootClasses xs) l) :
    f (secondQ U) = rootPairs pairCoeff xs := by
  rw [← newtonQ_eq_pairs,secondQ,map_add,AddMonoidHom.map_list_sum,List.map_map,
    map_zsmul,zsmul_eq_mul,Int.cast_ofNat,newtonQ]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply,map_zsmul,zsmul_eq_mul,h _ (secondTerms_ok t ht).2.1]
  · have e : f (grWord U 8) = rootClasses xs 8 := by
      change f (listWord U [7]) = _
      rw [h _ (by decide)]
      simp [wordValue]
    rw [e]

/-- Whitney 関係から、六つの列の補正が H(c)² の t² の係数に一致する。 -/
theorem secondSquare_whitney (f : G →+ R)
    (c e2 e3 e4 e5 e6 e7 e8 u1 u2 u3 u4 u5 u6 : R)
    (h8 : (8 : R) = 0)
    (w1 : u1 + c = 0)
    (w2 : u2 + c*u1 + 2*e2 = 0)
    (w3 : u3 + c*u2 + 2*(e2*u1 + e3) = 0)
    (w4 : u4 + c*u3 + 2*(e2*u2 + e3*u1 + e4) = 0)
    (w5 : u5 + c*u4 + 2*(e2*u3 + e3*u2 + e4*u1 + e5) = 0)
    (w6 : u6 + c*u5 + 2*(e2*u4 + e3*u3 + e4*u2 + e5*u1 + e6) = 0)
    (w7 : c*u6 + 2*(e2*u5 + e3*u4 + e4*u3 + e5*u2 + e6*u1 + e7) = 0)
    (w8 : 2*(e2*u6 + e3*u5 + e4*u4 + e5*u3 + e6*u2 + e7*u1 + e8) = 0)
    (orth : -4*c*e5 + 8*e2*e4 - 4*e3^2 + 4*e6 = 0)
    (q3 : f (grWord U 19) = c^5 * (2*e3))
    (q4 : f (grWord U 17) = c^4 * (2*e4))
    (q5 : f (grWord U 15) = c^3 * (2*e5))
    (q6 : f (grWord U 12) = c^2 * (2*e6))
    (q7 : f (grWord U 9) = c * (2*e7))
    (q8 : f (grWord U 8) = 2*e8) :
    f (secondSquare U) = pairCoeff c c := by
  have w := whitney_eight c e2 e3 e4 e5 e6 e7 e8 u1 u2 u3 u4 u5 u6
    h8 w1 w2 w3 w4 w5 w6 w7 w8 orth
  simp only [secondSquare,map_zsmul,map_add,zsmul_eq_mul,Int.cast_ofNat,q3,q4,q5,q6,q7,q8,
    pairCoeff]
  linear_combination -9*w

#print axioms firstQ_roots
#print axioms firstSquare_roots
#print axioms secondQ_roots
#print axioms secondSquare_whitney
end H4.Stacks433.Two
end
