import H4EulerOrdered

/-!
# 順序を保った指数列への先頭の射影空間の追加

末尾の零は省略できる。三つの整数係数列の加法と、一つの新しい
変数で切断を繰り返したときの一次・二次の係数を計算する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated
open H4.Work.T09.GrNumbers.Ordered
open scoped Classical
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Lines
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000

theorem first_zero (l : List ℕ) : first 0 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons i l h => exact (congrArg (· + (↑(i-3) : ℤ) * (0:ℤ)) h).trans (by simp)

theorem second_zero (l : List ℕ) : second 0 0 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons i l h =>
    change second 0 0 0 l + (↑(i-3) : ℤ) * first 0 0 l +
      (↑(4*(i-6)+(i-6).choose 2) : ℤ) * 0 = 0
    rw [h,first_zero,mul_zero,mul_zero,add_zero,add_zero]

theorem first_add (p u a b : Coeff) (l : List ℕ) :
    first (p+a) (u+b) l = first p u l + first a b l := by
  induction l generalizing p u a b with
  | nil => rfl
  | cons i l ih =>
    simp only [first]
    have h := ih (fun t => p (i::t)) (fun t => u (i::t)) (fun t => a (i::t)) (fun t => b (i::t))
    simp only [Pi.add_apply]
    erw [h,mul_add]
    abel

theorem second_add (p u w a b c : Coeff) (l : List ℕ) :
    second (p+a) (u+b) (w+c) l = second p u w l + second a b c l := by
  induction l generalizing p u w a b c with
  | nil => rfl
  | cons i l ih =>
    simp only [second]
    have h := ih (fun t => p (i::t)) (fun t => u (i::t)) (fun t => w (i::t))
      (fun t => a (i::t)) (fun t => b (i::t)) (fun t => c (i::t))
    have g := first_add (fun t => p ((i-3)::t)) (fun t => u ((i-3)::t))
      (fun t => a ((i-3)::t)) (fun t => b ((i-3)::t)) l
    simp only [Pi.add_apply]
    erw [h,g,mul_add,mul_add]
    abel

def place (i : ℕ) (p : Coeff) : Coeff :=
  fun l => if l.headD 0 = i then p l.tail else 0

theorem place_cons (i j : ℕ) (p : Coeff) :
    (fun l => place i p (j::l)) = if j = i then p else 0 := by
  funext l
  by_cases h : j = i <;> simp [place,h]

private theorem shifted (n i r : ℕ) (a : ℕ → ℤ) (h : a 0 = 0) (z : ℤ) :
    a (n-r) * (if n-r = i then z else 0) = a i * (if n = i+r then z else 0) := by
  by_cases e : n = i + r
  · rw [if_pos e,show n-r = i by omega,if_pos rfl]
  rw [if_neg e,mul_zero]
  by_cases v : n-r = i
  · rw [show n-r = 0 by omega,h,zero_mul]
  rw [if_neg v,mul_zero]

private theorem first_place (p u : Coeff) (i j : ℕ) (l : List ℕ) :
    first (fun t => place i p (j::t)) (fun t => place i u (j::t)) l =
      if j = i then first p u l else 0 := by
  rw [place_cons,place_cons]
  split
  · rfl
  exact first_zero l

theorem place_first (p u : Coeff) (i : ℕ) (a : List ℕ) :
    first (place i p) (place i u) a =
      (if a.headD 0 = i then first p u a.tail else 0) +
      (i : ℤ) * (if a.headD 0 = i+3 then p a.tail else 0) := by
  cases a with
  | nil => simp [first,place]
  | cons n l =>
    rw [first,first_place]
    exact congrArg (_ + ·) (shifted n i 3 (fun n => n) rfl (p l))

theorem place_second (p u w : Coeff) (i : ℕ) (a : List ℕ) :
    second (place i p) (place i u) (place i w) a =
      (if a.headD 0 = i then second p u w a.tail else 0) +
      (i : ℤ) * (if a.headD 0 = i+3 then first p u a.tail else 0) +
      (↑(4*i+i.choose 2) : ℤ) * (if a.headD 0 = i+6 then p a.tail else 0) := by
  cases a with
  | nil => simp [second,place]
  | cons n l =>
    rw [second,first_place,place_cons,place_cons,place_cons]
    have e : second (if n=i then p else 0) (if n=i then u else 0) (if n=i then w else 0) l =
        if n=i then second p u w l else 0 := by
      split
      · rfl
      exact second_zero l
    rw [e]
    exact congrArg₂ (· + ·)
      (congrArg (_ + ·) (shifted n i 3 (fun n => n) rfl (first p u l)))
      (shifted n i 6 (fun n => ↑(4*n+n.choose 2)) (by simp) (p l))

#print axioms place_first
#print axioms place_second

end H4.Stacks433.EulerGeometry.Lines
end
