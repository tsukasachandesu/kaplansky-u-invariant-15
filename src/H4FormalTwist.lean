import Std

/-!
# 形式群則の座標変換と有限係数環

原稿 §7 の g+1 = 4·2^r（r ≥ 0）を扱う。
前半では可換環 A の任意の元について恒等式を証明する。A に多項式環を
取れば、変数に特定の数値を代入する必要はない。係数を 2 で割る操作は
`halfDelta` の漸化式で避ける。後半は有限係数環の全ての要素を対象にする。

このファイルでは Chow 群や幾何学的な押し出しを定義しない。
-/
namespace Kaplansky.Twist
open Lean.Grind
attribute [local instance] Semiring.natCast

variable {A : Type} [CommRing A]

def k (r : Nat) : Nat := 4 * 2^r

/-- v = −2u を代入した形式群則。 -/
def F (n : Nat) (u x y : A) : A := x + y + u * ((x + y)^n - x^n - y^n)

/-- 加法的形式群則への座標変換。 -/
def h (n : Nat) (u z : A) : A := z - u * z^n

/-- u³ = 0 のもとで h の逆になる多項式。 -/
def f (n : Nat) (u z : A) : A := z + u * z^n + (n : A) * u^2 * z^(2*n - 1)

theorem k_pos (r : Nat) : 0 < k r := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem square_step (r : Nat) (z : A) :
    z ^ (k (r+1)) = (z ^ (k r))^2 := by
  rw [show k (r+1) = k r + k r by unfold k; rw [Nat.pow_succ]; omega, Semiring.pow_add]
  grind

/-- 二項展開の中間項の和の半分を、可換環の中で除算せずに計算する。 -/
def halfDelta (x y : A) : Nat → A
  | 0 => 2*x^3*y + 3*x^2*y^2 + 2*x*y^3
  | r+1 => let t := halfDelta x y r
           x^(k r)*y^(k r) + 2*t*(x^(k r)+y^(k r)+t)

theorem even_delta (r : Nat) (x y : A) :
    (x+y)^(k r) - x^(k r) - y^(k r) = 2 * halfDelta x y r := by
  induction r with
  | zero =>
    change (x+y)^4 - x^4 - y^4 = 2 * halfDelta x y 0
    rw [halfDelta]
    grind
  | succ r ih =>
    rw [square_step, square_step, square_step, halfDelta]
    grind

/-- 8 = 0 のとき、2 の倍数を加えても k 乗は変わらない。 -/
theorem shift (eight : (8 : A) = 0) (r : Nat) (x t : A) :
    (x+2*t)^(k r) = x^(k r) := by
  induction r with
  | zero => change (x+2*t)^4 = x^4; grind
  | succ r ih => rw [square_step, square_step, ih]

theorem strict (eight : (8 : A) = 0) (r : Nat) (u x y : A) :
    h (k r) u (F (k r) u x y) = h (k r) u x + h (k r) u y := by
  let t := halfDelta x y r
  have ht : (x+y)^(k r) - x^(k r) - y^(k r) = 2*t := even_delta r x y
  have hs := shift eight r (x+y) (u*t)
  unfold h F
  rw [ht, show u*(2*t) = 2*(u*t) by grind, hs]
  grind

theorem doubling (eight : (8 : A) = 0) (r : Nat) (u z : A) :
    F (k r) u z z = 2*z - 2*u*z^(k r) := by
  have hs := shift eight r 0 z
  have hz : (0 : A)^(k r) = 0 := by
    have hn := k_pos r
    rw [show k r = k r - 1 + 1 by omega, Semiring.pow_succ, Semiring.mul_zero]
  unfold F
  rw [show z + z = 0 + 2*z by grind, hs, hz]
  grind

/-- u³ = 0 を使った一次の展開。ここでは 8 = 0 を必要としない。 -/
theorem first_order (m : Nat) (u z t : A) (hu : u^3 = 0) :
    u*(z+u*t)^(m+1) = u*z^(m+1) + ((m+1 : Nat) : A)*u^2*t*z^m := by
  induction m with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ m ih =>
    rw [Semiring.pow_succ (z+u*t) (m+1), Semiring.pow_succ z (m+1),
        ← Semiring.mul_assoc u, ih, Semiring.natCast_succ (m+1), Semiring.pow_succ z m]
    grind

theorem second_order (m : Nat) (u z t : A) (hu : u^3 = 0) :
    u^2*(z+u*t)^m = u^2*z^m := by
  induction m with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]
  | succ m ih =>
    rw [Semiring.pow_succ (z+u*t), Semiring.pow_succ z, ← Semiring.mul_assoc, ih]
    grind

theorem f_h (n : Nat) (hn : 0 < n) (u z : A) (hu : u^3 = 0) :
    f n u (h n u z) = z := by
  have ha := first_order (n-1) u z (-(z^n)) hu
  have hb := second_order (2*n-1) u z (-(z^n)) hu
  rw [show n-1+1 = n by omega] at ha
  have hc : z^(2*n-1) = z^n*z^(n-1) := by
    rw [show 2*n-1 = n+(n-1) by omega, Semiring.pow_add]
  unfold f h
  rw [show z - u*z^n = z+u*(-(z^n)) by grind, Semiring.mul_assoc (n : A), hb, ha, hc]
  grind

theorem h_f (n : Nat) (hn : 0 < n) (u z : A) (hu : u^3 = 0) :
    h n u (f n u z) = z := by
  let t := z^n + (n : A)*u*z^(2*n-1)
  have ha := first_order (n-1) u z t hu
  rw [show n-1+1 = n by omega] at ha
  have hc : z^(2*n-1) = z^n*z^(n-1) := by
    rw [show 2*n-1 = n+(n-1) by omega, Semiring.pow_add]
  have hf : f n u z = z + u*t := by unfold f t; grind
  unfold h
  rw [hf, ha]
  unfold t
  rw [hc]
  grind

theorem injective_h (n : Nat) (hn : 0 < n) (u : A) (hu : u^3 = 0)
    {x y : A} (he : h n u x = h n u y) : x = y := by
  exact (f_h n hn u x hu).symm.trans ((congrArg (f n u) he).trans (f_h n hn u y hu))

theorem coordinate (eight : (8 : A) = 0) (r : Nat) (u x y : A) (hu : u^3 = 0) :
    F (k r) u (f (k r) u x) (f (k r) u y) = f (k r) u (x+y) := by
  apply injective_h _ (k_pos r) u hu
  rw [strict eight, h_f _ (k_pos r) _ _ hu, h_f _ (k_pos r) _ _ hu, h_f _ (k_pos r) _ _ hu]

theorem assoc (eight : (8 : A) = 0) (r : Nat) (u x y z : A) (hu : u^3 = 0) :
    F (k r) u (F (k r) u x y) z = F (k r) u x (F (k r) u y z) := by
  apply injective_h _ (k_pos r) u hu
  simp only [strict eight, Semiring.add_assoc]

theorem comm (n : Nat) (u x y : A) : F n u x y = F n u y x := by
  unfold F
  rw [Semiring.add_comm x y]
  grind

theorem unit (n : Nat) (hn : 0 < n) (u x : A) : F n u x 0 = x := by
  have hz : (0 : A)^n = 0 := by
    rw [show n = n-1 + 1 by omega, Semiring.pow_succ, Semiring.mul_zero]
  unfold F
  rw [Semiring.add_zero, hz]
  grind

def v (u : A) := -(2*u)

theorem over_v (r : Nat) (u x y : A) :
    F (k r) u x y = x + y + v u * (-halfDelta x y r) := by
  unfold F v
  rw [even_delta]
  grind

theorem relations (eight : (8 : A) = 0) (u : A) :
    v u ^ 3 = 0 ∧ 4 * v u = 0 ∧ 2 * v u ^ 2 = 0 := by
  unfold v
  grind

theorem inverse (eight : (8 : A) = 0) (r : Nat) (u x : A) (hu : u^3 = 0) :
    F (k r) u x (f (k r) u (-(h (k r) u x))) = 0 := by
  apply injective_h _ (k_pos r) u hu
  rw [strict eight, h_f _ (k_pos r) _ _ hu]
  have hz : (0 : A)^(k r) = 0 := by
    have hn := k_pos r
    rw [show k r = k r - 1 + 1 by omega, Semiring.pow_succ, Semiring.mul_zero]
  unfold h
  rw [hz]
  grind

/-! ## 15 変数の例での多項式 -/

theorem fourth (u x y : A) :
    F 4 u x y = x + y + v u * (-(2*x^3*y + 3*x^2*y^2 + 2*x*y^3)) := by
  unfold F v
  grind

theorem fourth_coordinate (u z : A) :
    f 4 u z = z + u * z^4 + 4 * u^2 * z^7 := by
  unfold f
  change z + u * z^4 + ((4 : Nat) : A) * u^2 * z^7 = _
  grind

theorem fourth_doubling (eight : (8 : A) = 0) (u z : A) :
    F 4 u z z = 2*z + v u * z^4 := by
  have hp : F 4 u z z = 2*z - 2*u*z^4 := doubling eight 0 u z
  unfold v
  rw [hp]
  grind

/-! ## 一つの Chern 根に対する補正因子 -/

def theta (n : Nat) (u z : A) := 1 + u*z^(n-1) + (n : A)*u^2*z^(2*(n-1))

def todd (n : Nat) (u z : A) := 1 - u*z^(n-1) + (1-(n : A))*u^2*z^(2*(n-1))

theorem theta_scale (n : Nat) (hn : 0 < n) (u z : A) :
    z * theta n u z = f n u z := by
  have h1 : z^n = z^(n-1)*z :=
    (congrArg (fun m : Nat => z^m) (show n = n-1+1 by omega)).trans (Semiring.pow_succ z _)
  have h2 : z^(2*n-1) = z^(2*(n-1))*z := by
    rw [show 2*n-1 = 2*(n-1)+1 by omega, Semiring.pow_succ z]
  unfold f theta
  rw [h1, h2]
  grind

theorem theta_todd (n : Nat) (u z : A) (hu : u^3 = 0) :
    theta n u z * todd n u z = 1 := by
  unfold theta todd
  rw [show 2*(n-1) = (n-1)+(n-1) by omega, Semiring.pow_add]
  grind

/-- 法 2 の場合に使う z ↦ z + uz² の加法性。 -/
theorem sq_additive (two : (2 : A) = 0) (u x y : A) :
    (x+y) + u*(x+y)^2 = (x + u*x^2) + (y + u*y^2) := by
  grind

/-! ## v ↦ −2u による R から B = (ℤ/8)[u]/(u³) への埋め込み -/

abbrev RCoord := Fin 8 × Fin 4 × Fin 2
abbrev BCoord := Fin 8 × Fin 8 × Fin 8

def lift4 (b : Fin 4) : Fin 8 := ⟨(6*b.val)%8, by omega⟩
def lift2 (c : Fin 2) : Fin 8 := ⟨(4*c.val)%8, by omega⟩

/-- a + bv + cv² ↦ a + 6bu + 4cu²。 -/
def embed : RCoord → BCoord
  | (a,b,c) => (a, lift4 b, lift2 c)

theorem embed_injective {x y : RCoord} (he : embed x = embed y) : x = y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  simp only [embed, lift4, lift2, Prod.mk.injEq, Fin.mk.injEq] at he
  obtain ⟨rfl,hb,hc⟩ := he
  have h1 : b = e := by omega
  have h2 : c = f := by omega
  rw [h1,h2]


def mod4 (a : Fin 8) : Fin 4 := ⟨a.val%4, by omega⟩
def mod2 {m : Nat} (a : Fin m) : Fin 2 := ⟨a.val%2, by omega⟩

def radd (x y : RCoord) : RCoord :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
def badd (x y : BCoord) : BCoord :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def rmul : RCoord → RCoord → RCoord
  | (a,b,c), (d,e,w) =>
      (a*d, mod4 a * e + b * mod4 d, mod2 a * w + mod2 b * mod2 e + c * mod2 d)

def bmul : BCoord → BCoord → BCoord
  | (a,b,c), (d,e,w) => (a*d, a*e+b*d, a*w+b*e+c*d)

theorem embed_zero : embed (0,0,0) = (0,0,0) := by decide

theorem embed_one : embed (1,0,0) = (1,0,0) := by decide

theorem embed_add (x y : RCoord) : embed (radd x y) = badd (embed x) (embed y) := by
  have h4 : ∀ a b : Fin 4, lift4 (a+b) = lift4 a + lift4 b := by decide
  have h2 : ∀ a b : Fin 2, lift2 (a+b) = lift2 a + lift2 b := by decide
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,w⟩
  simp only [embed, radd, badd, h4, h2]

theorem embed_mul (x y : RCoord) : embed (rmul x y) = bmul (embed x) (embed y) := by
  have h4 : ∀ a b : Fin 4, lift4 (a+b) = lift4 a + lift4 b := by decide
  have h2 : ∀ a b : Fin 2, lift2 (a+b) = lift2 a + lift2 b := by decide
  have l4 : ∀ a b, lift4 (mod4 a * b) = a * lift4 b := by decide
  have r4 : ∀ a b, lift4 (a * mod4 b) = lift4 a * b := by decide
  have l2 : ∀ (a : Fin 8) b, lift2 (mod2 a * b) = a * lift2 b := by decide
  have r2 : ∀ a (b : Fin 8), lift2 (a * mod2 b) = lift2 a * b := by decide
  have cross : ∀ a b : Fin 4, lift2 (mod2 a * mod2 b) = lift4 a * lift4 b := by decide
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,w⟩
  simp only [embed, rmul, bmul, h4, h2, l4, r4, l2, r2, cross]


end Kaplansky.Twist

