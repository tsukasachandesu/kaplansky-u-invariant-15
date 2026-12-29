import H4Generic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# 命題 9 と有限段の保存（15 変数）
Lean 4.31.0, mathlib v4.31.0。係数と指数の主定理は H4.D.finite。
H4.Step.proposition9 と H4.Tower.descend の幾何学的な適用には入力が残る。
分割版または係数のみの独立版と同時に import しないこと。
-/

/-! ## Coeff -/
section
/-!
# §§7–8. The 64-element ring and its detector, for m = 15
The three coordinates are the coefficients of 1, v, v² (in that order).
Multiplication is truncated convolution, not the product ring multiplication.
-/

namespace H4

abbrev Z8 := ZMod 8
abbrev Z4 := ZMod 4
abbrev Z2 := ZMod 2

def down : Z8 →+* Z4 := ZMod.castHom (by decide : 4 ∣ 8) _
def bit : Z4 →+* Z2 := ZMod.castHom (by decide : 2 ∣ 4) _

def R := Z8 × Z4 × Z2

namespace R

instance : AddCommGroup R := inferInstanceAs (AddCommGroup (Z8 × Z4 × Z2))
instance : DecidableEq R := inferInstanceAs (DecidableEq (Z8 × Z4 × Z2))
instance : Fintype R := inferInstanceAs (Fintype (Z8 × Z4 × Z2))

def mk (a : Z8) (b : Z4) (c : Z2) : R := (a,b,c)
def a (r : R) : Z8 := (show Z8 × Z4 × Z2 from r).1
def b (r : R) : Z4 := (show Z8 × Z4 × Z2 from r).2.1
def c (r : R) : Z2 := (show Z8 × Z4 × Z2 from r).2.2

@[ext] theorem ext {r s : R} (ha : r.a = s.a) (hb : r.b = s.b) (hc : r.c = s.c) :
    r = s := Prod.ext ha (Prod.ext hb hc)

@[simp] theorem a_mk (x y z) : (mk x y z).a = x := rfl
@[simp] theorem b_mk (x y z) : (mk x y z).b = y := rfl
@[simp] theorem c_mk (x y z) : (mk x y z).c = z := rfl
@[simp] theorem a_zero : (0 : R).a = 0 := rfl
@[simp] theorem b_zero : (0 : R).b = 0 := rfl
@[simp] theorem c_zero : (0 : R).c = 0 := rfl
@[simp] theorem a_add (r s : R) : (r + s).a = r.a + s.a := rfl
@[simp] theorem b_add (r s : R) : (r + s).b = r.b + s.b := rfl
@[simp] theorem c_add (r s : R) : (r + s).c = r.c + s.c := rfl

instance : One R := ⟨mk 1 0 0⟩
instance : Mul R where
  mul r s := mk (r.a * s.a) (down r.a * s.b + r.b * down s.a)
    (bit (down r.a) * s.c + bit r.b * bit s.b + r.c * bit (down s.a))

@[simp] theorem a_one : (1 : R).a = 1 := rfl
@[simp] theorem b_one : (1 : R).b = 0 := rfl
@[simp] theorem c_one : (1 : R).c = 0 := rfl
@[simp] theorem a_mul (r s : R) : (r * s).a = r.a * s.a := rfl
@[simp] theorem b_mul (r s : R) : (r * s).b = down r.a * s.b + r.b * down s.a := rfl
@[simp] theorem c_mul (r s : R) : (r * s).c =
    bit (down r.a) * s.c + bit r.b * bit s.b + r.c * bit (down s.a) := rfl

instance : CommRing R where
  one_mul r := by ext <;> simp
  mul_one r := by ext <;> simp
  mul_assoc r s t := by ext <;> simp <;> ring
  mul_comm r s := by ext <;> simp <;> ring
  left_distrib r s t := by ext <;> simp <;> ring
  right_distrib r s t := by ext <;> simp <;> ring
  zero_mul r := by ext <;> simp
  mul_zero r := by ext <;> simp

def v : R := mk 0 1 0
theorem card : Fintype.card R = 64 := by
  change Fintype.card (Z8 × Z4 × Z2) = _
  simp [Fintype.card_prod, ZMod.card, Z8, Z4, Z2]
theorem eight : (8 : R) = 0 := by decide
theorem cube : v ^ 3 = 0 := by decide
theorem four_v : 4 * v = 0 := by decide
theorem two_v_sq : 2 * v ^ 2 = 0 := by decide
theorem v_sq_ne : v ^ 2 ≠ 0 := by decide

theorem v_mul (r : R) : v * r = mk 0 (down r.a) (bit r.b) := by
  ext <;> simp [v]

theorem v_sq_mul (r : R) : v ^ 2 * r = mk 0 0 (bit (down r.a)) := by
  rw [sq, mul_assoc, v_mul, v_mul]
  simp

def value (r : R) : Z8 := r.a - 2 * (r.b.val : Z8) + 4 * (r.c.val : Z8)

private theorem twice_add : ∀ x y : Z4,
    (2 : Z8) * ((x + y).val : Z8) = 2 * (x.val : Z8) + 2 * (y.val : Z8) := by decide
private theorem four_add : ∀ x y : Z2,
    (4 : Z8) * ((x + y).val : Z8) = 4 * (x.val : Z8) + 4 * (y.val : Z8) := by decide

theorem value_add (r s : R) : value (r + s) = value r + value s := by
  simp only [value, a_add, b_add, c_add, twice_add, four_add]
  ring

def detector : R →+ Z8 := AddMonoidHom.mk' value value_add

@[simp] theorem detector_mk (x y z) : detector (mk x y z) =
    x - 2 * (y.val : Z8) + 4 * (z.val : Z8) := rfl

theorem detector_v_mul (r : R) : detector (v * r) = -2 * detector r := by
  have h : ∀ (x : Z8) (y : Z4) (z : Z2),
      detector (mk 0 (down x) (bit y)) = -2 * detector (mk x y z) := by decide
  rw [v_mul]
  exact h r.a r.b r.c

theorem expansion (r : R) :
    r = r.a.val • (1 : R) + r.b.val • v + r.c.val • (v ^ 2) := by
  have h : ∀ (x : Z8) (y : Z4) (z : Z2),
      mk x y z = x.val • (1 : R) + y.val • v + z.val • (v ^ 2) := by decide
  exact h r.a r.b r.c

theorem detector_mul (r s : R) : detector (r * s) = detector r * detector s := by
  have hv : detector v = -2 := by decide
  have h1 : detector 1 = 1 := by decide
  conv_lhs => rw [expansion r]
  conv_rhs => rw [expansion r]
  simp only [add_mul, smul_mul_assoc, map_add, map_nsmul, one_mul, sq, mul_assoc v v s,
    detector_v_mul, h1, hv]
  simp only [nsmul_eq_mul]
  ring

/-- Evaluation at −2, in the ungraded ring. -/
def ev : R →+* Z8 := { detector with
  map_one' := by decide
  map_mul' := detector_mul }

theorem detected : detector (v ^ 2) = 4 := by decide
theorem killed_C₂ : detector (2 + v) = 0 := by decide
theorem killed_vC₅ : detector (v * (2 + v)) = 0 := by decide

def modTwo : R →+* Z2 where
  toFun r := bit (down r.a)
  map_zero' := by simp
  map_one' := by simp
  map_mul' _ _ := by simp
  map_add' _ _ := by simp

/-- The conclusion of (9) on the remainder. No cancellation of v. -/
theorem flag_value (r : R) (hr : modTwo r = 0) : down (detector (v * r)) = 0 := by
  have h : ∀ x : Z8, ∀ y : Z4, bit (down x) = 0 →
      down (detector (mk 0 (down x) (bit y))) = 0 := by decide
  rw [v_mul]
  exact h r.a r.b hr

theorem double_zero (x : Z8) (hx : down x = 0) : x + x = 0 := by
  exact (show ∀ z : Z8, down z = 0 → z + z = 0 by decide) x hx

theorem twice_v_of_modTwo (r : R) (hr : modTwo r = 1) : v ^ 2 * r = v ^ 2 := by
  rw [v_sq_mul, show bit (down r.a) = 1 from hr]
  decide

/-- Normal form in the kernel, with integral coefficients as on p. 12. -/
theorem kernel_normal (r : R) (h : detector r = 0) :
    r = ((r.b.val : ℤ) - 2 * r.c.val) • (2 + v) +
      (r.c.val : ℤ) • (v * (2 + v)) := by
  have hn : ∀ x : Z8, ∀ y : Z4, ∀ z : Z2, detector (mk x y z) = 0 →
      mk x y z = ((y.val : ℤ) - 2 * z.val) • (2 + v) +
        (z.val : ℤ) • (v * (2 + v)) := by decide
  exact hn r.a r.b r.c h

/-- The kernel has one element above every pair of higher coefficients. -/
def kernelEquiv : {r : R // detector r = 0} ≃ Z4 × Z2 where
  toFun r := (r.val.b, r.val.c)
  invFun p := ⟨mk (2 * (p.1.val : Z8) - 4 * (p.2.val : Z8)) p.1 p.2,
    by rw [detector_mk]; ring⟩
  left_inv r := by
    apply Subtype.ext
    have h : r.val.a - 2 * (r.val.b.val : Z8) + 4 * (r.val.c.val : Z8) = 0 := r.property
    exact ext (show 2 * (r.val.b.val : Z8) - 4 * (r.val.c.val : Z8) = r.val.a by
      linear_combination -h) rfl rfl
  right_inv _ := rfl

theorem kernel_card : Fintype.card {r : R // detector r = 0} = 8 := by
  rw [Fintype.card_congr kernelEquiv]
  simp [Fintype.card_prod, ZMod.card, Z4, Z2]

end R
end H4
end

/-! ## Descent -/
section
/-!
# §8.2 D, 15 変数。三つの係数と指数の有限段の計算

このモジュールでは実際の多様体を量化しない。Edge は式 (8)–(10) を
単独の特殊類の係数に写した関係。Edge の定義に (H) は含まれない。
以下で (H) の保存より強い、C₂ の整数倍を法とする合同を示す。
-/
namespace H4.D

/-- 単独の特殊類に関する C₂, v C₅ の三つ組。 -/
def A : R := 2 + R.v
def B : R := R.v * A

/-- 左辺 z は基礎体上の類、右辺 w は拡大体上の類の三つ組。
同じ γ が二つの等式に現れることが重要。 -/
def Edge (z w : R) : Prop :=
  ∃ (n : ℤ) (γ u : R), w = n • A + R.v * γ ∧
    down (R.detector u) = 0 ∧ z = u + u + R.v * γ

/-- (9) を満たす u の二倍は 0 か 2C₂。 -/
theorem double_cases (u : R) (h : down (R.detector u) = 0) :
    u + u = 0 ∨ u + u = A + A := by
  have t : ∀ (a : Z8) (b : Z4) (c : Z2),
      down (R.detector (R.mk a b c)) = 0 →
      R.mk a b c + R.mk a b c = 0 ∨ R.mk a b c + R.mk a b c = A + A := by decide
  exact t u.a u.b u.c h

/-- 同じ z から C₂ の補正だけで w が得られる。 -/
theorem Edge.correct {z w : R} (e : Edge z w) : ∃ k : ℤ, w = z + k • A := by
  obtain ⟨n,γ,u,rfl,h,rfl⟩ := e
  rcases double_cases u h with hu | hu
  · exact ⟨n, by rw [hu, zero_add, add_comm]⟩
  · exact ⟨n-2, by rw [hu, sub_smul, two_zsmul]; abel⟩

/-- z の第1係数は 4 で割り切れる。 -/
theorem Edge.first {z w : R} (e : Edge z w) : down z.a = 0 := by
  obtain ⟨n,γ,u,_,h,rfl⟩ := e
  rcases double_cases u h with hu | hu
  · rw [hu, zero_add, R.v_mul, R.a_mk, map_zero]
  · rw [hu, R.a_add, R.v_mul, R.a_mk, add_zero]
    decide

/-- 第1係数が 4 の倍数なら z は (9) と (10) の型に書ける。
この逆向きは係数環での実現だけを主張する。 -/
theorem split_first (z : R) (hz : down z.a = 0) :
    ∃ γ u : R, down (R.detector u) = 0 ∧ z = u + u + R.v * γ := by
  have t : ∀ (a : Z8) (b : Z4) (c : Z2), down a = 0 →
      let u := if a = 0 then (0 : R) else A
      let r := R.mk a b c - (u + u)
      down (R.detector u) = 0 ∧
        R.mk a b c = u + u + R.v * R.mk r.b.val r.c.val 0 := by decide
  exact ⟨_, _, t z.a z.b z.c hz⟩

theorem edge_iff (z w : R) :
    Edge z w ↔ down z.a = 0 ∧ ∃ k : ℤ, w = z + k • A := by
  constructor
  · intro e
    exact ⟨e.first,e.correct⟩
  · rintro ⟨hz,k,rfl⟩
    obtain ⟨γ,u,h,rfl⟩ := split_first z hz
    rcases double_cases u h with hu | hu
    · exact ⟨k,γ,u,by rw [hu,zero_add,add_comm],h,rfl⟩
    · exact ⟨k+2,γ,u,by rw [hu,add_smul,two_zsmul]; abel,h,rfl⟩

/-- 係数関係の n 回の合成。 -/
inductive Path : ℕ → R → R → Prop where
  | nil (z : R) : Path 0 z z
  | cons {n : ℕ} {x y z : R} (head : Edge x y) (tail : Path n y z) :
      Path (n+1) x z

theorem Path.snoc {n : ℕ} {x y z : R} (p : Path n x y) (e : Edge y z) :
    Path (n+1) x z := by
  induction p with
  | nil => exact .cons e (.nil _)
  | cons f _ ih => exact .cons f (ih e)

theorem Path.correct {n : ℕ} {z w : R} (p : Path n z w) :
    ∃ k : ℤ, w = z + k • A := by
  induction p with
  | nil => exact ⟨0,by rw [zero_smul,add_zero]⟩
  | cons e _ ih =>
    obtain ⟨m,hm⟩ := e.correct
    obtain ⟨k,hk⟩ := ih
    exact ⟨m+k,by rw [hk,hm,add_smul,add_assoc]⟩

/-- 正の長さで到達可能な三つ組の対は、長さ 1 のときと同じ。 -/
theorem path_succ_iff (n : ℕ) (z w : R) : Path (n+1) z w ↔ Edge z w := by
  constructor
  · intro p
    have h := p.correct
    cases p with
    | cons e _ => exact (edge_iff _ _).mpr ⟨e.first,h⟩
  · intro e
    induction n with
    | zero => exact .cons e (.nil _)
    | succ n ih =>
      have loop : Edge z z := (edge_iff _ _).mpr ⟨e.first,0,by rw [zero_smul,add_zero]⟩
      exact .cons loop ih

theorem Path.value {n : ℕ} {z w : R} (p : Path n z w) :
    R.detector w = R.detector z := by
  obtain ⟨k,hk⟩ := p.correct
  rw [hk,map_add,map_zsmul,show R.detector A = 0 from R.killed_C₂,smul_zero,add_zero]

theorem Path.last {n : ℕ} {z w : R} (p : Path n z w) : w.c = z.c := by
  induction p with
  | nil => rfl
  | @cons n x y z e _ ih =>
    obtain ⟨k,hk⟩ := e.correct
    have h : (k • A).c = 0 := by
      let proj : R →+ Z2 := AddMonoidHom.mk' R.c R.c_add
      change proj (k • A) = 0
      rw [map_zsmul, show proj A = 0 by decide,smul_zero]
    rw [ih, hk, R.c_add, h, add_zero]

/-- 16 変数の一段について §2 から使う二つの数値的制限。
i,j は指数そのものではなく、その底 2 の対数。 -/
def Index (i j : ℕ) : Prop := i ≤ j+1 ∧ (2*i+3 ≤ 16 → j = i)

theorem Index.lower {i j : ℕ} (e : Index i j) (hi : 6 ≤ i) : 6 ≤ j := by
  obtain ⟨half,keep⟩ := e
  omega

/-- §8.1 の C₂, vC₅ が生成する部分群。 -/
def start (w : R) : Prop := ∃ m n : ℤ, w = m • A + n • B

theorem start_iff (w : R) : start w ↔ R.detector w = 0 := by
  constructor
  · rintro ⟨m,n,rfl⟩
    rw [map_add,map_zsmul,map_zsmul,show R.detector A = 0 from R.killed_C₂,
        show R.detector B = 0 from R.killed_vC₅,smul_zero,smul_zero,zero_add]
  · intro h
    exact ⟨_,_,R.kernel_normal w h⟩

/-- (I) を満たす初期高さと二つの生成元から始め、添字の制限と
(8)–(10) の係数関係で n 回進んで得る集合。段数の上限はない。 -/
def reachable : ℕ → ℕ → R → Prop
  | 0, j, w => 6 ≤ j ∧ start w
  | n+1, j, w => ∃ i z, reachable n i z ∧ Index i j ∧ Edge z w

/-- D の係数と指数に関する閉じた定理。初期の二つの生成元だけから
各段で (I) と (H) を得る。逆向きでは z = n • vC₅, u = 0 を取る。 -/
theorem finite (n j : ℕ) (w : R) :
    reachable n j w ↔ 6 ≤ j ∧ R.detector w = 0 := by
  induction n generalizing j w with
  | zero => rw [reachable,start_iff]
  | succ n ih =>
    rw [reachable]
    constructor
    · rintro ⟨i,z,prev,ij,e⟩
      obtain ⟨hi,hz⟩ := (ih i z).mp prev
      have p : Path 1 z w := .cons e (.nil _)
      exact ⟨ij.lower hi,p.value.trans hz⟩
    · rintro ⟨hj,hw⟩
      obtain ⟨a,b,rfl⟩ := (start_iff _).mpr hw
      have hb : R.detector (b • B) = 0 := by
        rw [map_zsmul,show R.detector B = 0 from R.killed_vC₅,smul_zero]
      refine ⟨j,b • B,(ih j _).mpr ⟨hj,hb⟩,⟨by omega, fun _ => rfl⟩,a,b • A,0,?_,?_,?_⟩
      · rw [B,mul_smul_comm]
      · rw [map_zero,map_zero]
      · rw [B,zero_add,zero_add,mul_smul_comm]

/-- 各段の係数集合が厳密に 8 元であること。 -/
theorem eight (n : ℕ) :
    Fintype.card {r : R // R.detector r = 0} = 8 ∧
    ∀ j : ℕ, 6 ≤ j → {r : R | reachable n j r} = {r : R | R.detector r = 0} := by
  refine ⟨R.kernel_card,?_⟩
  intro j hj
  ext r
  exact (finite n j r).trans (and_iff_right hj)

/-- (9) を省くと (8), (10) だけでは (H) は従わない。
これは係数の例であり、体拡大の反例ではない。 -/
theorem without_parity :
    ∃ z w γ u : R, w = (0 : ℤ) • A + R.v * γ ∧ z = u + u + R.v * γ ∧
      R.detector z = 0 ∧ R.detector w = 4 ∧ down (R.detector u) ≠ 0 := by
  exact ⟨B,R.v^2,R.v,R.v,by decide⟩

end H4.D
end

/-! ## Index -/
section
/-!
# §2, §5. 指数低下の際の二つの次元評価

n+2 変数の対角形式の偶クリフォード代数から除法環への準同型があれば、
最初のベクトルと残りのベクトルとの積の像は n+1 個の反可換な非零元を与える。
この準同型の存在を指数低下から導く定理そのものは仮定として残る。
-/
namespace H4.IndexReduction

variable {k D : Type} [Field k] [DivisionRing D] [Algebra k D] {n : ℕ}

/-- n 個の生成元と、もう一つの生成元 t。 -/
structure Generators (D : Type) [DivisionRing D] (n : ℕ) where
  x : Fin n → D
  t : D
  nonzero : ∀ i, x i ≠ 0
  tn : t ≠ 0
  anti : ∀ i j, i ≠ j → x i * x j = -(x j * x i)
  extra : ∀ i, t * x i = -(x i * t)

namespace Generators
variable (g : Generators D n)

def flip (i : Fin n) : D := g.x i * g.t
theorem flip_ne (i : Fin n) : g.flip i ≠ 0 := mul_ne_zero (g.nonzero i) g.tn

theorem flip_self (i : Fin n) : g.flip i * g.x i = -(g.x i * g.flip i) := by
  rw [flip,mul_assoc,g.extra,mul_neg]

theorem flip_other (i j : Fin n) (hne : i ≠ j) : g.flip i * g.x j = g.x j * g.flip i := by
  rw [flip,mul_assoc,g.extra,mul_neg,← mul_assoc,g.anti i j hne,neg_mul,neg_neg,mul_assoc]

/-- 各部分集合の積に対応する非零元。積の順序は固定しなくてよい。 -/
theorem word (S : Finset (Fin n)) :
    ∃ y : D, y ≠ 0 ∧ ∀ i, g.flip i * y = if i ∈ S then -(y * g.flip i) else y * g.flip i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨y,hy,eq⟩ := ih
    refine ⟨g.x j * y,mul_ne_zero (g.nonzero j) hy,?_⟩
    intro i
    by_cases he : i = j
    · subst i
      rw [if_pos (Finset.mem_insert_self _ _),← mul_assoc,g.flip_self,neg_mul,mul_assoc,
        eq,if_neg hj,mul_assoc]
    · rw [← mul_assoc,g.flip_other i j he,mul_assoc,eq,mul_assoc]
      by_cases hm : i ∈ S <;> simp [he,hm]

end Generators

/-- 非零の共通固有ベクトルを符号の違いで分離する。 -/
theorem independent (k : Type) [Field k] [CharZero k] [Algebra k D]
    (f : Fin n → D) (fnz : ∀ i, f i ≠ 0) (w : Finset (Fin n) → D)
    (nz : ∀ s, w s ≠ 0)
    (sign : ∀ s i, f i * w s = if i ∈ s then -(w s * f i) else w s * f i) :
    LinearIndependent k w := by
  classical
  have isolate : ∀ (T : Finset (Finset (Fin n))) (a : Finset (Fin n) → k),
      (∑ s ∈ T, a s • w s) = 0 → ∀ s ∈ T, a s = 0 := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro a h s hs
      by_cases only : ∀ t ∈ T, t = s
      · rw [Finset.sum_eq_single_of_mem s hs (fun t ht ne => (ne (only t ht)).elim)] at h
        exact (smul_eq_zero.mp h).resolve_right (nz s)
      push Not at only
      obtain ⟨t,ht,hne⟩ := only
      have hne_of_ne := hne
      rw [Ne,Finset.ext_iff] at hne
      obtain ⟨i,diff⟩ := not_forall.mp hne
      let b := fun u : Finset (Fin n) => if i ∈ u then -a u else a u
      have h' : ∑ u ∈ T, b u • w u = 0 := by
        apply mul_right_cancel₀ (fnz i)
        rw [zero_mul, ← mul_zero (f i), ← h, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro u _
        rw [smul_mul_assoc,mul_smul_comm,sign]
        by_cases hu : i ∈ u <;> simp [b,hu]
      let c := fun u => if i ∈ t then b u + a u else b u - a u
      have hc : ∑ u ∈ T, c u • w u = 0 := by
        by_cases hit : i ∈ t
        · simp only [c, if_pos hit, add_smul,Finset.sum_add_distrib,h',h,add_zero]
        · simp only [c, if_neg hit, sub_smul,Finset.sum_sub_distrib,h',h,sub_zero]
      have ct : c t = 0 := by by_cases hit : i ∈ t <;> simp [c,b,hit]
      rw [← Finset.sum_erase_add _ _ ht,ct,zero_smul,add_zero] at hc
      have cs := ih _ (Finset.erase_ssubset ht) c hc s (Finset.mem_erase.mpr ⟨Ne.symm hne_of_ne,hs⟩)
      have ha : a s + a s = 0 := by
        by_cases hit : i ∈ t
        · have his : i ∉ s := fun hh => diff (iff_of_true hit hh)
          simpa only [c,b,if_pos hit,if_neg his] using cs
        · have his : i ∈ s := Classical.byContradiction fun hh => diff (iff_of_false hit hh)
          have eq : -(a s + a s) = 0 := by
            simpa only [c,b,if_neg hit,if_pos his,sub_eq_add_neg,neg_add] using cs
          exact neg_eq_zero.mp eq
      rw [← two_mul] at ha
      exact (mul_eq_zero.mp ha).resolve_left (by norm_num)
  exact Fintype.linearIndependent_iff.mpr fun a h s => isolate _ a h s (Finset.mem_univ s)

theorem dim_bound (k : Type) [Field k] [CharZero k] [Algebra k D] [Module.Finite k D]
    (g : Generators D n) : 2^n ≤ Module.finrank k D := by
  choose w nw hw using g.word
  have h := (independent k g.flip g.flip_ne w nw hw).fintype_card_le_finrank
  rwa [Fintype.card_finset,Fintype.card_fin] at h

open CliffordAlgebra

/-- 偶クリフォード代数から除法環への準同型。
e₀, eᵢ, e∞ は直交基底に取るベクトルで、証明に使う直交関係だけを記す。 -/
structure CliffordInput (k : Type) [Field k] (D : Type) [DivisionRing D]
    [Algebra k D] (n : ℕ) where
  Q : QuadraticForm k (Fin (n+2) → k)
  φ : even Q →ₐ[k] D
  e₀ : Fin (n+2) → k
  e : Fin n → Fin (n+2) → k
  last : Fin (n+2) → k
  base_ne : Q e₀ ≠ 0
  nonzero : ∀ i, Q (e i) ≠ 0
  last_ne : Q last ≠ 0
  orthogonal : ∀ i j, i ≠ j → Q.IsOrtho (e i) (e j)
  end_ortho : ∀ i, Q.IsOrtho last (e i)
  ortho_base : ∀ i, Q.IsOrtho (e i) e₀
  last_base : Q.IsOrtho last e₀

namespace CliffordInput
variable (c : CliffordInput k D n)

def h : EvenHom c.Q D := (even.ι c.Q).compr₂ c.φ

theorem skew {a b} (ho : c.Q.IsOrtho a b) : c.h.bilin a b = -c.h.bilin b a := by
  change c.φ ((even.ι c.Q).bilin a b) = -c.φ ((even.ι c.Q).bilin b a)
  rw [← map_neg]
  exact congrArg c.φ (Subtype.ext (ι_mul_ι_comm_of_isOrtho ho))

theorem ne {x} (hx : c.Q x ≠ 0) : c.h.bilin c.e₀ x ≠ 0 := by
  intro hz
  have e := c.h.contract_mid c.e₀ x c.e₀
  rw [hz,zero_mul,c.h.contract] at e
  have h0 := (smul_eq_zero.mp e.symm).resolve_left hx
  exact c.base_ne ((algebraMap k D).injective (h0.trans (map_zero _).symm))

theorem product {x y} (ho : c.Q.IsOrtho x c.e₀) :
    c.h.bilin c.e₀ x * c.h.bilin c.e₀ y = -(c.Q c.e₀ • c.h.bilin x y) := by
  rw [← neg_neg (c.h.bilin c.e₀ x), ← c.skew ho, neg_mul,c.h.contract_mid]

theorem anticommute {x y} (hx : c.Q.IsOrtho x c.e₀) (hy : c.Q.IsOrtho y c.e₀)
    (hxy : c.Q.IsOrtho x y) :
    c.h.bilin c.e₀ x * c.h.bilin c.e₀ y = -(c.h.bilin c.e₀ y * c.h.bilin c.e₀ x) := by
  rw [c.product hx,c.product hy,c.skew hxy,smul_neg]

def generators : Generators D n where
  x i := c.h.bilin c.e₀ (c.e i)
  t := c.h.bilin c.e₀ c.last
  nonzero i := c.ne (c.nonzero i)
  tn := c.ne c.last_ne
  anti i j he := c.anticommute (c.ortho_base i) (c.ortho_base j) (c.orthogonal i j he)
  extra i := c.anticommute c.last_base (c.ortho_base i) (c.end_ortho i)

open QuadraticMap

/-- 実際の非退化二次形式から直交基底を選ぶ。 -/
theorem ofHom [Invertible (2 : k)] (Q : QuadraticForm k (Fin (n+2) → k))
    (hQ : Q.associated.SeparatingLeft) (φ : even Q →ₐ[k] D) :
    Nonempty (CliffordInput k D n) := by
  have hb := LinearMap.BilinForm.exists_orthogonal_basis (QuadraticForm.associated_isSymm k Q)
  rw [Module.finrank_pi,Fintype.card_fin] at hb
  obtain ⟨b,hb⟩ := hb
  have nz := hb.not_isOrtho_basis_self_of_separatingLeft hQ
  simp_rw [associated_eq_self_apply] at nz
  have ortho : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j) := by
    intro i j hij
    exact (Q.associated_isOrtho).mp (hb hij)
  let a : Fin (n+2) := ⟨n, by omega⟩
  let t : Fin (n+2) := ⟨n+1, by omega⟩
  let mid : Fin n → Fin (n+2) := fun i => ⟨i.val,by omega⟩
  exact ⟨⟨Q,φ,b a,fun i => b (mid i),b t,nz _,fun i => nz _,nz _,
    fun i j h => ortho _ _ (by simp [mid]; omega),
    fun i => ortho _ _ (by simp [t,mid]; omega),
    fun i => ortho _ _ (by simp [a,mid]; omega),
    ortho _ _ (by simp [t,a])⟩⟩

/-- Dimension bound for any representation of the even Clifford algebra
of a nondegenerate quadratic form in a finite-dimensional division algebra. -/
theorem bound [Invertible (2 : k)] [CharZero k] [Module.Finite k D]
    (Q : QuadraticForm k (Fin (n+2) → k))
    (hQ : Q.associated.SeparatingLeft) (φ : even Q →ₐ[k] D) :
    2 ^ n ≤ Module.finrank k D := by
  obtain ⟨data⟩ := ofHom Q hQ φ
  exact dim_bound k data.generators

theorem bound_dim [Invertible (2 : k)] [CharZero k] [Module.Finite k D]
    {d : ℕ} (Q : QuadraticForm k (Fin d → k))
    (hQ : Q.associated.SeparatingLeft) (φ : even Q →ₐ[k] D) :
    2 ^ (d-2) ≤ Module.finrank k D := by
  match d with
  | 0 | 1 => exact Module.finrank_pos
  | n+2 => exact bound Q hQ φ

end CliffordInput

/-- 準同型と列加群に由来する代数的入力。
T は純超越中間体、L/T は次数 2 以下、D は元の除法環の T への拡大。
W は L 上で分解した行列環の列加群。D と L は W に作用する。
実際の関数体に対してこれらを構成する部分はここでは扱わない。 -/
structure Drop (d i j : ℕ) where
  T : Type
  [tf : Field T]
  [char : CharZero T]
  L : Type
  [lf : Field L]
  [extL : Algebra T L]
  [finL : Module.Finite T L]
  quadratic : Module.finrank T L ≤ 2
  D : Type
  [divD : DivisionRing D]
  [algD : Algebra T D]
  [finD : Module.Finite T D]
  dimension : Module.finrank T D = 2^(2*i)
  [two : Invertible (2 : T)]
  Q : QuadraticForm T (Fin d → T)
  nondegenerate : Q.associated.SeparatingLeft
  φ : even Q →ₐ[T] D
  W : Type
  [addW : AddCommGroup W]
  [overT : Module T W]
  [overD : Module D W]
  [overL : Module L W]
  [towerD : IsScalarTower T D W]
  [towerL : IsScalarTower T L W]
  columns : Module.finrank L W = 2^(i+j)

attribute [instance] Drop.tf Drop.char Drop.two Drop.lf Drop.extL Drop.finL Drop.divD
  Drop.algD Drop.finD Drop.addW Drop.overT Drop.overD Drop.overL Drop.towerD Drop.towerL

namespace Drop
variable {d i j : ℕ} (b : Drop d i j)

include b in
theorem threshold : d ≤ 2*i+2 := by
  have h := CliffordInput.bound_dim b.Q b.nondegenerate b.φ
  rw [b.dimension, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  omega

include b in
theorem half : i ≤ j+1 := by
  have h := (Module.finrank_mul_finrank b.T b.D b.W).trans
    (Module.finrank_mul_finrank b.T b.L b.W).symm
  rw [b.dimension,b.columns] at h
  have e : 0 < Module.finrank b.T b.L := Module.finrank_pos
  have p : 0 < Module.finrank b.D b.W := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at h
    exact (Nat.mul_pos e (Nat.pow_pos (by decide : 0 < 2))).ne' h.symm
  have upper : 2^(2*i) ≤ 2^(i+j+1) := by
    calc
      _ ≤ 2^(2*i) * Module.finrank b.D b.W := Nat.le_mul_of_pos_right _ p
      _ = Module.finrank b.T b.L * 2^(i+j) := h
      _ ≤ 2 * 2^(i+j) := Nat.mul_le_mul_right _ b.quadratic
      _ = _ := (pow_succ' _ _).symm
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at upper
  omega
end Drop

/-- 指数が変化した場合にだけ上記の代数的入力を使う。 -/
def Reduction (d i j : ℕ) : Prop := j ≠ i → Nonempty (Drop d i j)

namespace Reduction
variable {d i j : ℕ} (r : Reduction d i j)
include r in
theorem half : i ≤ j+1 := by
  by_cases e : j = i
  · omega
  obtain ⟨b⟩ := r e
  exact b.half

include r in
theorem keep (h : 2*i+3 ≤ d) : j = i := by
  by_contra e
  obtain ⟨b⟩ := r e
  have := b.threshold
  omega

include r in
theorem keep16 (hd : d = 16) (hi : 6 ≤ i) : 6 ≤ j := by
  have x := r.half
  have y := r.keep
  omega
end Reduction

end H4.IndexReduction
end

/-! ## Presentation -/
section
/-! # The polynomial presentation of the coefficient ring (manuscript p. 9). -/
namespace H4.R
noncomputable section
open Polynomial

def constants : Z8 →+* R where
  toFun x := mk x 0 0
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

def relations : Ideal Z8[X] := Ideal.span {X^3, 4*X, 2*X^2}

abbrev Model := Z8[X] ⧸ relations
def π : Z8[X] →+* Model := Ideal.Quotient.mk relations
def w : Model := π X
def atV : Z8[X] →+* R := eval₂RingHom constants v
@[simp] theorem atV_X : atV X = v := by simp [atV]
@[simp] theorem atV_C (x : Z8) : atV (C x) = mk x 0 0 := by
  change atV (C x) = constants x
  simp [atV]

theorem kill : relations ≤ RingHom.ker atV := by
  apply Ideal.span_le.mpr
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;>
    simp [RingHom.mem_ker, map_ofNat, cube, four_v, two_v_sq]

def toR : Model →+* R :=
  Ideal.Quotient.lift relations atV (fun _ h => RingHom.mem_ker.mp (kill h))

@[simp] theorem toR_π (p : Z8[X]) : toR (π p) = atV p := rfl

theorem eight_eq : (8 : Model) = 0 := by
  have h : (8 : Z8) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (π.comp C) h

theorem model_rel : w^3 = 0 ∧ 4*w = 0 ∧ 2*w^2 = 0 := by
  have h (p : Z8[X]) (hp : p ∈ ({X^3, 4*X, 2*X^2} : Set Z8[X])) : π p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
  have h3 := h (X^3) (by simp)
  have h4 := h (4*X) (by simp)
  have h2 := h (2*X^2) (by simp)
  rw [map_pow π] at h3
  rw [map_mul π, map_ofNat π] at h4
  rw [map_mul π, map_ofNat π, map_pow π] at h2
  exact ⟨h3,h4,h2⟩

private theorem mod_scalar (i n : ℕ) (x : Model) (hx : (n : Model) * x = 0) :
    ((i % n : ℕ) : Model) * x = (i : Model) * x := by
  have h := congrArg (fun t : ℕ => (t : Model)*x) (Nat.mod_add_div i n)
  simp only [Nat.cast_add,Nat.cast_mul,add_mul, mul_right_comm (n : Model) _ x, hx,
    zero_mul, add_zero] at h
  exact h

def back (r : R) : Model :=
  r.a.val * (1 : Model) + r.b.val * w + r.c.val * w^2

theorem back_add (r s : R) : back (r+s) = back r + back s := by
  have h8 : ((8 : ℕ) : Model) * 1 = 0 := by rw [mul_one, Nat.cast_ofNat, eight_eq]
  have h4 : ((4 : ℕ) : Model) * w = 0 := by rw [Nat.cast_ofNat, model_rel.2.1]
  have h2 : ((2 : ℕ) : Model) * w^2 = 0 := by rw [Nat.cast_ofNat, model_rel.2.2]
  simp only [back, a_add, b_add, c_add, ZMod.val_add, mod_scalar _ 8 _ h8,
    mod_scalar _ 4 _ h4, mod_scalar _ 2 _ h2, Nat.cast_add]
  ring

theorem back_v (r : R) : back (v*r) = w * back r := by
  have h4 : ((4 : ℕ) : Model) * w = 0 := by rw [Nat.cast_ofNat, model_rel.2.1]
  have h2 : ((2 : ℕ) : Model) * w^2 = 0 := by rw [Nat.cast_ofNat, model_rel.2.2]
  rw [v_mul]
  simp only [back,a_mk,b_mk,c_mk,ZMod.val_zero,Nat.cast_zero,zero_mul,zero_add,
    down,bit,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,
    mod_scalar _ 4 _ h4, mod_scalar _ 2 _ h2]
  linear_combination -(r.c.val : Model) * model_rel.1

theorem back_poly (p : Z8[X]) : back (atV p) = π p := by
  induction p using Polynomial.induction_on with
  | C x =>
    rw [atV_C]
    simp only [back,a_mk,b_mk,c_mk,ZMod.val_zero,Nat.cast_zero,zero_mul,mul_one,add_zero]
    exact (show π (C (x.val : Z8)) = (x.val : Model) by rw [map_natCast,map_natCast])
      |>.symm.trans (by rw [ZMod.natCast_zmod_val])
  | add p q hp hq => rw [map_add, back_add, hp, hq, map_add]
  | monomial i x ih =>
    rw [pow_succ', mul_left_comm, map_mul atV, atV_X, back_v, ih, w, ← map_mul π]

theorem back_left (x : Model) : back (toR x) = x := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact back_poly p

theorem back_right (r : R) : toR (back r) = r := by
  have h : toR w = v := by rw [w, toR_π, atV_X]
  simp only [back, map_add, map_mul, map_natCast, map_one, map_pow, h]
  simpa only [nsmul_eq_mul] using (expansion r).symm

def presentation : Model ≃+* R :=
  RingEquiv.ofBijective toR ⟨Function.LeftInverse.injective back_left,
    Function.RightInverse.surjective back_right⟩

theorem generator : presentation (π X) = v := atV_X

end
end H4.R
end

/-! ## FormalLaw -/
section
/-!
# §7 補題 8 の g = 3 の場合

P は整数係数で展開してから評価する。したがって 2 が零因子でも定義できる。
多項式恒等式を示した後、形式的冪級数環で評価し、mathlib の FormalGroup を構成する。
-/

namespace H4

section Polynomial

variable {A : Type*} [CommRing A]

/-- (x⁴ + y⁴ − (x+y)⁴)/2 を整数係数で書いたもの。 -/
def correction (x y : A) : A := x * y * (-(2 * x ^ 2 + 3 * x * y + 2 * y ^ 2))

theorem correction_twice (x y : A) :
    2 * correction x y = x ^ 4 + y ^ 4 - (x + y) ^ 4 := by
  unfold correction
  ring

theorem correction_symm (x y : A) : correction x y = correction y x := by
  unfold correction
  ring

theorem cocycle (x y z : A) :
    correction x y + correction (x + y) z = correction y z + correction x (y + z) := by
  unfold correction
  ring

theorem translate (v : A) (hv₂ : 2 * v ^ 2 = 0) (hv₃ : v ^ 3 = 0) (t b z : A) :
    v * correction (t + v * b) z = v * correction t z := by
  unfold correction
  linear_combination -(3 * t ^ 2 * z + 3 * t * z ^ 2 + z ^ 3) * b * hv₂ -
    (6 * t * z + 3 * z ^ 2 + 2 * v * z * b) * b ^ 2 * hv₃

def law (v x y : A) : A := x + y + v * correction x y

theorem law_comm (v x y : A) : law v x y = law v y x := by
  rw [law, law, add_comm x y, correction_symm x y]

@[simp] theorem law_zero (v x : A) : law v x 0 = x := by simp [law, correction]
@[simp] theorem zero_law (v x : A) : law v 0 x = x := by simp [law, correction]

theorem law_assoc (v : A) (hv₂ : 2 * v ^ 2 = 0) (hv₃ : v ^ 3 = 0) (x y z : A) :
    law v (law v x y) z = law v x (law v y z) := by
  unfold law
  rw [translate v hv₂ hv₃, correction_symm x (y + z + _), translate v hv₂ hv₃,
    correction_symm (y + z) x]
  linear_combination v * cocycle x y z

theorem doubling (v : A) (hv : 4 * v = 0) (x : A) :
    law v x x = 2 * x + v * x ^ 4 := by
  unfold law correction
  linear_combination -2 * x ^ 4 * hv

end Polynomial

noncomputable section

open MvPowerSeries Finsupp

name_power_vars X₀, X₁ over R
name_power_vars Y₀, Y₁, Y₂ over R

/-- R 上の二変数形式的冪級数 F。 -/
def series : MvPowerSeries (Fin 2) R := law (C R.v) X₀ X₁

theorem series_const : series.constantCoeff = 0 := by
  simp [series, law, correction]

theorem series_lin_X : series.coeff (single 0 1) = 1 := by
  have hd : X₁ ∣ C R.v * correction X₀ X₁ :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hv := X_dvd_iff.mp hd (single 0 1) (by simp)
  simp [series, law, coeff_index_single_X, hv]

theorem series_lin_Y : series.coeff (single 1 1) = 1 := by
  have hd : X₀ ∣ C R.v * correction X₀ X₁ :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hv := X_dvd_iff.mp hd (single 1 1) (by simp)
  simp [series, law, coeff_index_single_X, hv]

variable {σ : Type*}

/-- 代入はこの多項式の評価と一致する。 -/
theorem series_subst {x y : MvPowerSeries σ R} (h : HasSubst ![x, y]) :
    series.subst ![x, y] = law (C R.v) x y := by
  have hC : substAlgHom h (C R.v) = C R.v := by rw [substAlgHom_apply, subst_C]
  rw [← substAlgHom_apply h]
  simp only [series, law, correction, hC, substAlgHom_X, map_add, map_mul, map_pow, map_neg,
    map_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem series_assoc :
    series.subst ![series.subst ![Y₀, Y₁], Y₂] =
      series.subst ![Y₀, series.subst ![Y₁, Y₂]] := by
  rw [series_subst (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 series_const),
      series_subst (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 series_const),
      series_subst .X_X, series_subst .X_X]
  apply law_assoc
  · simpa only [map_mul, map_pow, map_ofNat, map_zero] using
      congrArg (C (σ := Fin 3)) R.two_v_sq
  · simpa only [map_pow, map_zero] using congrArg (C (σ := Fin 3)) R.cube

/-- 補題 8 に現れる可換な一次元形式群則。 -/
def formalLaw : FormalGroup R where
  toPowerSeries := series
  zero_constantCoeff := series_const
  lin_coeff_X := series_lin_X
  lin_coeff_Y := series_lin_Y
  assoc := series_assoc

instance : formalLaw.IsComm where
  comm := by
    change series = series.subst ![X₁, X₀]
    rw [series_subst .X_X]
    exact law_comm _ _ _

/-- 倍加級数を形式的冪級数の等式として示す。 -/
theorem formal_doubling (i : σ) :
    formalLaw.toPowerSeries.subst ![X i, X i] = 2 * X i + C R.v * X i ^ 4 := by
  change series.subst ![X i, X i] = _
  rw [series_subst .X_X]
  apply doubling
  simpa only [map_mul, map_ofNat, map_zero] using congrArg (C (σ := σ)) R.four_v

end

end H4
end

/-! ## Quadric -/
section
/-! # §§7.2, 8. Linear sections and incidence. D is the dimension of the quadric. -/

namespace H4

structure Theory where
  carrier : Type
  ring : CommRing carrier
  coeff : letI := ring; R →+* carrier

attribute [instance] Theory.ring
instance : CoeSort Theory Type := ⟨Theory.carrier⟩

namespace Theory
def v (T : Theory) : T := T.coeff R.v
theorem four (T : Theory) : 4 * T.v = 0 := by
  simpa [v, map_ofNat] using congrArg T.coeff R.four_v
theorem twice (T : Theory) : 2 * T.v ^ 2 = 0 := by
  simpa [v, map_ofNat] using congrArg T.coeff R.two_v_sq
theorem nil (T : Theory) : T.v ^ 3 = 0 := by
  simpa [v] using congrArg T.coeff R.cube
end Theory

/-- The ambient embedding Q ↪ ℙ^(D+1). The subgroup linear consists of
linear-space terms in the split cell basis. High-degree classes have no
hyperplane summands. Distinct linear spaces of the chosen basis push to
distinct elements of the projective bundle basis. -/
structure Quadric (D : ℕ) where
  Q : Theory
  P : Theory
  H : Q
  z : P
  plane : ℕ → Q
  push : Q →+ P
  linear : AddSubgroup Q
  plane_mem : ∀ k, 2*k ≤ D → plane k ∈ linear
  high : ∀ m, D < 2*m → H ^ m ∈ linear
  stable : ∀ x ∈ linear, Q.v * x ∈ linear
  inj : Set.InjOn push linear
  projection : ∀ x, push (H * x) = z * push x
  scalar : ∀ x, push (Q.v * x) = P.v * push x
  divisor : push 1 = law P.v z z
  linearSpace : ∀ k, 2*k ≤ D → push (plane k) = z ^ (D + 1 - k)
  top : z ^ (D+2) = 0

namespace Quadric
variable {D : ℕ} (X : Quadric D)

theorem push_power (m : ℕ) : X.push (X.H ^ m) = X.z ^ m * (2 * X.z + X.P.v * X.z ^ 4) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mul, X.divisor, doubling _ X.P.four]
  | succ i ih => rw [pow_succ', X.projection, ih, ← mul_assoc, ← pow_succ']

/-- Equation (5), with both linear-space terms present. -/
theorem section_formula (l : ℕ) (lo : 3 ≤ l) (hi : 2*l < D) :
    X.H ^ (D-l) = X.plane l + X.plane l + X.Q.v * X.plane (l-3) := by
  have a := X.plane_mem l (by omega)
  have b := X.plane_mem (l-3) (by omega)
  apply X.inj (X.high _ (by omega)) (X.linear.add_mem (X.linear.add_mem a a) (X.stable _ b))
  rw [X.push_power, map_add, map_add, X.scalar, X.linearSpace l (by omega),
    X.linearSpace (l-3) (by omega), show D + 1 - l = D-l+1 by omega,
    show D + 1 - (l-3) = D-l+4 by omega, pow_add, pow_add]
  ring

/-- Equation (5) when l < 3. No negative dimensional space occurs. -/
theorem section_short (l : ℕ) (lo : l < 3) (hi : 2*l < D) :
    X.H ^ (D-l) = X.plane l + X.plane l := by
  have a := X.plane_mem l (by omega)
  have hz : X.z ^ (D - l) * X.z ^ 4 = 0 := by
    rw [← pow_add, show D - l + 4 = D + 2 + (2 - l) by omega, pow_add, X.top, zero_mul]
  apply X.inj (X.high _ (by omega)) (X.linear.add_mem a a)
  rw [X.push_power, map_add, X.linearSpace l (by omega),
    show D+1-l = D-l+1 by omega, pow_succ]
  linear_combination X.P.v * hz

theorem eleven (Y : Quadric 14) : Y.H^11 = Y.plane 3 + Y.plane 3 + Y.Q.v * Y.plane 0 :=
  Y.section_formula 3 (by decide) (by decide)

end Quadric

/-- Split V and the incidence map r_* p^* from the 13-dimensional quadric.
single sums the coefficients of the single Eᵢ's in the split basis.
No multiplicativity of this additive projection is assumed. -/
structure Split where
  A : Theory
  Q : Quadric 13
  corr : Q.Q →+ A
  corr_v : ∀ t, corr (Q.Q.v * t) = A.v * corr t
  C₁ : A
  single : A →+ R
  single_v : ∀ t, single (A.v * t) = R.v * single t
  plane_coord : ∀ i, i ≤ 6 → single (corr (Q.plane i)) = 1
  square_coord : single (C₁ ^ 2) = 0

namespace Split
variable (s : Split)
def C (i : ℕ) : s.A := s.corr (s.Q.H ^ (5+i))
def E (i : ℕ) : s.A := s.corr (s.Q.plane (8-i))
def lambda8 : s.A →+ Z8 := R.detector.comp s.single

theorem C₂ : s.C 2 = s.E 2 + s.E 2 + s.A.v * s.E 5 := by
  have h : s.Q.H^7 = s.Q.plane 6 + s.Q.plane 6 + s.Q.Q.v * s.Q.plane 3 :=
    s.Q.section_formula 6 (by decide) (by decide)
  change s.corr (s.Q.H^7) = _
  rw [h, map_add, map_add, s.corr_v]
  rfl

theorem C₅ : s.C 5 = s.E 5 + s.E 5 + s.A.v * s.E 8 := by
  have h : s.Q.H^10 = s.Q.plane 3 + s.Q.plane 3 + s.Q.Q.v * s.Q.plane 0 :=
    s.Q.section_formula 3 (by decide) (by decide)
  change s.corr (s.Q.H^10) = _
  rw [h, map_add, map_add, s.corr_v]
  rfl

theorem C₈ : s.C 8 = s.E 8 + s.E 8 := by
  have h : s.Q.H^13 = s.Q.plane 0 + s.Q.plane 0 :=
    s.Q.section_short 0 (by decide) (by decide)
  change s.corr (s.Q.H^13) = _
  rw [h, map_add]
  rfl

theorem single_E {i : ℕ} (lo : 2 ≤ i) (hi : i ≤ 8) : s.single (s.E i) = 1 :=
  s.plane_coord _ (by omega)

theorem single_C₂ : s.single (s.C 2) = 2 + R.v := by
  rw [s.C₂, map_add, map_add, s.single_v, s.single_E (i:=2) (by decide) (by decide),
    s.single_E (i:=5) (by decide) (by decide), mul_one, one_add_one_eq_two]

theorem single_C₅ : s.single (s.C 5) = 2 + R.v := by
  rw [s.C₅, map_add, map_add, s.single_v, s.single_E (i:=5) (by decide) (by decide),
    s.single_E (i:=8) (by decide) (by decide), mul_one, one_add_one_eq_two]

theorem low₁ : s.lambda8 (s.C₁ ^ 2) = 0 := by
  rw [lambda8, AddMonoidHom.comp_apply, s.square_coord, map_zero]

theorem low₂ : s.lambda8 (s.C 2) = 0 := by
  rw [lambda8, AddMonoidHom.comp_apply, s.single_C₂, R.killed_C₂]

theorem single_v_sq (t : s.A) : s.single (s.A.v ^ 2 * t) = R.v ^ 2 * s.single t := by
  rw [sq, mul_assoc, s.single_v, s.single_v, ← mul_assoc, ← sq]

end Split
end H4
end

/-! ## LinearFlag -/
section
/-! # The point inside the projective 3-space, on K-valued points
The step from these point sets to closed immersions and their fundamental
classes is part of the geometric input in Projection.
-/
namespace H4
noncomputable section
variable {k : Type} [Field k]

abbrev Projective3 (k : Type) [Field k] := Projectivization k (Fin 4 → k)
abbrev Projective15 (k : Type) [Field k] := Projectivization k (Fin 16 → k)

/-- First and last members of an isotropic flag of type (1,2,3,4). -/
structure LinearFlag (k : Type) [Field k] where
  q : QuadraticForm k (Fin 16 → k)
  x : Projective15 k
  W : Submodule k (Fin 16 → k)
  dim : Module.finrank k W = 4
  nested : x.submodule ≤ W
  isotropic : ∀ y ∈ W, q y = 0

namespace LinearFlag
variable (f : LinearFlag k)

def basis : (Fin 4 → k) ≃ₗ[k] f.W :=
  (Module.finBasisOfFinrankEq k f.W f.dim).equivFun.symm

def inclusion : (Fin 4 → k) →ₗ[k] (Fin 16 → k) :=
  f.W.subtype.comp f.basis.toLinearMap

theorem inj : Function.Injective f.inclusion :=
  f.W.subtype_injective.comp f.basis.injective

def plane : Projective3 k → Projective15 k :=
  Projectivization.map f.inclusion f.inj

theorem plane_injective : Function.Injective f.plane :=
  Projectivization.map_injective f.inclusion f.inj

theorem range_iff (p : Projective15 k) : p ∈ Set.range f.plane ↔ p.submodule ≤ f.W := by
  constructor
  · rintro ⟨r,rfl⟩
    induction r using Projectivization.ind with
    | _ y hy =>
      rw [plane, Projectivization.map_mk, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact (f.basis y).property
  · intro hp
    have hm : p.rep ∈ f.W := by
      rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at hp
      exact hp
    let a : f.W := ⟨p.rep, hm⟩
    let y := f.basis.symm a
    have he : f.inclusion y = p.rep := by
      change (f.basis (f.basis.symm a)).val = _
      rw [LinearEquiv.apply_symm_apply]
    have hy : y ≠ 0 := fun h => p.rep_nonzero (by rw [← he, h, map_zero])
    refine ⟨Projectivization.mk k y hy, ?_⟩
    rw [plane, Projectivization.map_mk]
    simpa only [he] using congrArg (fun v : {z : Fin 16 → k // z ≠ 0} =>
      Projectivization.mk k v.val v.property)
      (show (⟨f.inclusion y, fun h => p.rep_nonzero (he.symm.trans h)⟩ :
        {z : Fin 16 → k // z ≠ 0}) = ⟨p.rep,p.rep_nonzero⟩ from Subtype.ext he) |>.trans
          p.mk_rep

theorem first_mem : f.x ∈ Set.range f.plane := (f.range_iff f.x).mpr f.nested

theorem on_quadric (p : Projective3 k) (y : Fin 16 → k) (hy : y ∈ (f.plane p).submodule) :
    f.q y = 0 := f.isotropic y ((f.range_iff _).mp ⟨p,rfl⟩ hy)

end LinearFlag
end
end H4
end

/-! ## Chow -/
section
/-!
# §6, 補題 7（15 変数）から §8.2 の余次元 2 の生成へ

幾何学的な入力は `QuadricBundle`, `Flag`, `Data` の各フィールドに分けた。
以下では `CH²` および Picard 群を加法群として扱う。分裂後の基底は
ℤ 上の基底とは仮定せず、ℤ₍₂₎ 上の生成から得られる奇数倍の表示を使う。
-/

namespace H4.Chow

/-- 旗の各段で変わるアーベル群。 -/
structure GroupData where
  carrier : Type
  group : AddCommGroup carrier

attribute [instance] GroupData.group
instance : CoeSort GroupData Type := ⟨GroupData.carrier⟩

/-- 整係数でねじれがないこと。 -/
def NoTorsion (A : Type) [AddCommGroup A] : Prop :=
  ∀ (n : ℤ), n ≠ 0 → ∀ x : A, n • x = 0 → x = 0

theorem NoTorsion.of_embedding {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (h : NoTorsion B) (f : A →+ B) (hf : Function.Injective f) : NoTorsion A := by
  intro n hn x hx
  apply hf
  rw [map_zero]
  exact h n hn (f x) (by rw [← map_zsmul, hx, map_zero])

/-- `B,Y` は底と全空間の CH²。d は定義二次形式の次元、h は
偶クリフォード代数の指数の底 2 の対数。相対次元は r = d − 2。 -/
structure QuadricBundle (B Y : GroupData) (d h : ℕ) where
  pic : GroupData
  splitPic : GroupData
  picRes : pic →+ splitPic
  picInj : Function.Injective picRes
  splitPicFree : NoTorsion splitPic
  generic : GroupData
  restrictGeneric : Y →+ generic
  /-- Karpenko の定理の必要な向き。 -/
  neighbor : Prop
  karpenko : 5 ≤ d → ∀ (n : ℤ), n ≠ 0 → ∀ z : generic,
    n • z = 0 → z ≠ 0 → neighbor
  /-- 3 重 Pfister 形式の隣接形式なら余次元 8 − d の補形式が存在する。
  分裂するテンソル積による指数の上界を、補形式の指数の対数 c で表す。 -/
  complement : neighbor → d ≤ 8 ∧ ∃ c : ℕ, h ≤ c ∧ 2 * c ≤ 8 - d
  pull : B →+ Y
  hyperPull : pic →+ Y
  /-- 真閉部分集合の上にあるサイクルの既約成分の類。 -/
  vertical : Set Y
  overDivisor : Set Y
  overCodimTwo : Set Y
  localization : ∀ z, restrictGeneric z = 0 → z ∈ AddSubgroup.closure vertical
  dimension : ∀ z ∈ vertical, z ∈ overCodimTwo ∨ z ∈ overDivisor
  /-- ファイバーが幾何学的に整であることによる引き戻しの記述。 -/
  fullFiber : ∀ z ∈ overCodimTwo, ∃ a : B, z = pull a
  /-- 因子の一般点での Picard 群の計算と有理同値の拡張。 -/
  spreadDivisor : ∀ z ∈ overDivisor, ∃ b : pic,
    z - hyperPull b ∈ AddSubgroup.closure overCodimTwo
  /-- π_*(H^(r−1) · −) と π_*(H^r · −)。 -/
  lower : Y →+ pic
  upper : Y →+ B
  lowerPull : ∀ a, lower (pull a) = 0
  lowerHyper : ∀ b, lower (hyperPull b) = (2 : ℤ) • b
  upperPull : ∀ a, upper (pull a) = (2 : ℤ) • a

namespace QuadricBundle

variable {B Y : GroupData} {d h : ℕ} (Q : QuadricBundle B Y d h)

theorem fromBase {z : Y} (hz : z ∈ AddSubgroup.closure Q.overCodimTwo) :
    ∃ a : B, z = Q.pull a := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz => exact Q.fullFiber z hz
  | zero => exact ⟨0, (map_zero Q.pull).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (map_add Q.pull a b).symm⟩
  | neg x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨-a, (map_neg Q.pull a).symm⟩

/-- 一般ファイバーで消える類の表示 z = π* a + H π* b。 -/
theorem decompose {z : Y} (hz : Q.restrictGeneric z = 0) :
    ∃ (a : B) (b : Q.pic), z = Q.pull a + Q.hyperPull b := by
  have hloc := Q.localization z hz
  clear hz
  induction hloc using AddSubgroup.closure_induction with
  | mem z hz =>
    rcases Q.dimension z hz with h₂ | h₁
    · obtain ⟨a, ha⟩ := Q.fullFiber z h₂
      exact ⟨a, 0, by rw [map_zero, add_zero, ha]⟩
    · obtain ⟨b, hb⟩ := Q.spreadDivisor z h₁
      obtain ⟨a, ha⟩ := Q.fromBase hb
      exact ⟨a, b, sub_eq_iff_eq_add.mp ha⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, e, rfl⟩ := hy
    exact ⟨a + c, b + e, by rw [map_add, map_add]; abel⟩
  | neg x _ hx =>
    obtain ⟨a, b, rfl⟩ := hx
    exact ⟨-a, -b, by rw [map_neg, map_neg]; abel⟩

/-- 二つの押し出しを順に用いる。π_*(H^r H π* b) の公式は不要。 -/
theorem noTorsion (hb : NoTorsion B) (hg : NoTorsion Q.generic) : NoTorsion Y := by
  intro n hn z hz
  have hg0 := hg n hn (Q.restrictGeneric z) (by rw [← map_zsmul, hz, map_zero])
  obtain ⟨a, b, hform⟩ := Q.decompose hg0
  have hp := Q.splitPicFree.of_embedding Q.picRes Q.picInj
  have hl := hp n hn (Q.lower z) (by rw [← map_zsmul, hz, map_zero])
  rw [hform, map_add, Q.lowerPull, zero_add, Q.lowerHyper] at hl
  have hzero := hp 2 (by decide) b hl
  rw [hzero, map_zero, add_zero] at hform
  have hu := hb n hn (Q.upper z) (by rw [← map_zsmul, hz, map_zero])
  rw [hform, Q.upperPull] at hu
  rw [hform, hb 2 (by decide) a hu, map_zero]

end QuadricBundle

/-- i 本の直線を選んだ後で用いる二次形式の次元（0 ≤ i < 6）。 -/
def dimAt (i : ℕ) : ℕ := 15 - 2 * i

/-- 等方直線を 1 本ずつ選ぶ 6 段の旗。height i は各段の指数の底 2 の対数。
指数が変わる場合の準同型と列加群、および指数が次数を割ることによる上界を使う。 -/
structure Flag where
  level : ℕ → GroupData
  base : NoTorsion (level 0)
  height : ℕ → ℕ
  degree : ∀ i, i < 6 → height i ≤ 7 - i
  reduction : ∀ i, i < 5 → IndexReduction.Reduction (dimAt i) (height i) (height (i+1))
  bundle : ∀ i, i < 6 → QuadricBundle (level i) (level (i+1)) (dimAt i) (height i)

namespace Flag

variable (F : Flag)

theorem half (i : ℕ) (hi : i < 5) : F.height i ≤ F.height (i+1) + 1 :=
  (F.reduction i hi).half

theorem stable (i : ℕ) (hi : i < 5) (hd : 2 * F.height i + 3 ≤ dimAt i) :
    F.height (i+1) = F.height i := (F.reduction i hi).keep hd

/-- 次元 9 以上の各段では、指数が 8 なら不変、16 以上なら半減を許す。 -/
theorem high (start : 3 ≤ F.height 0) (i : ℕ) (hi : i ≤ 4) : 3 ≤ F.height i := by
  induction i with
  | zero => exact start
  | succ i ih =>
    have prev := ih (by omega)
    by_cases h : F.height i = 3
    · rw [F.stable i (by omega) (by unfold dimAt; omega), h]
    · have := F.half i (by omega)
      omega

theorem lastIndices (start : 3 ≤ F.height 0) : F.height 4 = 3 ∧ F.height 5 = 2 := by
  have := F.high start 4 (by decide)
  have h₇ := F.degree 4 (by decide)
  have h₅ := F.degree 5 (by decide)
  have hh : F.height 4 ≤ F.height 5 + 1 := F.half 4 (by decide)
  omega

/-- 次元 15,13,11,9 では隣接形式の次元、次元 7,5 では指数が矛盾を与える。 -/
theorem genericFree (start : 3 ≤ F.height 0) (i : ℕ) (hi : i < 6) :
    NoTorsion (F.bundle i hi).generic := by
  intro n hn z hz
  by_contra hne
  have hN := (F.bundle i hi).karpenko (by unfold dimAt; omega) n hn z hz hne
  obtain ⟨hd, c, hc, hcomp⟩ := (F.bundle i hi).complement hN
  unfold dimAt at hd hcomp
  obtain ⟨h₇, h₅⟩ := F.lastIndices start
  have : i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl <;> omega

theorem free (start : 3 ≤ F.height 0) (i : ℕ) (hi : i ≤ 6) :
    NoTorsion (F.level i) := by
  induction i with
  | zero => exact F.base
  | succ i ih =>
    exact (F.bundle i hi).noTorsion (ih (by omega)) (F.genericFree start i hi)

end Flag

/-- §3 の補題 3, 4 から必要な次数 1, 2 の部分。W は極大等方部分空間の
直交グラスマン多様体。必要なら §3.1 の体拡大の後で W の群をとる。
`one`, `tailGroup` の余次元は 1, 27。`pair` は交積の次数。 -/
structure DegreePairing (I S : GroupData) (res : I →+ S) (e₂ : S) (h : ℕ) where
  one : GroupData
  splitOne : GroupData
  tailGroup : GroupData
  splitTail : GroupData
  resOne : one →+ splitOne
  resTail : tailGroup →+ splitTail
  /-- 式 (3) にある f* の ξ 係数。 -/
  xi : S →+ splitOne
  /-- 射影束公式による係数の有理性。 -/
  xi_rational : ∀ x : I, ∃ y : one, xi (res x) = resOne y
  x₁ : splitOne
  xi_e₂ : ∃ a : splitOne, xi e₂ = x₁ + (2 : ℤ) • a
  /-- x₂ ⋯ x₇ と、その 2^(h−1) 倍の有理性。 -/
  tail : splitTail
  tail_rational : ∃ z : tailGroup, resTail z = (2 : ℤ) ^ (h - 1) • tail
  pair : splitOne →+ splitTail →+ ℤ
  point : pair x₁ tail = 1
  /-- 体拡大で指数が保たれ、閉点が偶クリフォード代数を分裂させることからの入力。 -/
  degree_dvd : ∀ (y : one) (z : tailGroup), (2 : ℤ) ^ h ∣ pair (resOne y) (resTail z)

namespace DegreePairing

variable {I S : GroupData} {res : I →+ S} {e₂ : S} {h : ℕ} (P : DegreePairing I S res e₂ h)

/-- 交積の次数に対する整除関係でのみ 2^(h−1) を消去する。 -/
theorem even_pair (hh : 1 ≤ h) (y : P.one) :
    (2 : ℤ) ∣ P.pair (P.resOne y) P.tail := by
  obtain ⟨z, hz⟩ := P.tail_rational
  have hv := P.degree_dvd y z
  have he : (2 : ℤ) ^ h = 2 ^ (h - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hh]
  rw [hz, map_zsmul, zsmul_eq_mul, Int.cast_id, he] at hv
  exact (mul_dvd_mul_iff_left (pow_ne_zero (h - 1) (by decide : (2 : ℤ) ≠ 0))).mp hv

def coeff : S →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp ((P.pair.flip P.tail).comp P.xi)

theorem coeff_e₂ : P.coeff e₂ = 1 := by
  obtain ⟨a, ha⟩ := P.xi_e₂
  change (P.pair.flip P.tail (P.xi e₂) : ZMod 2) = 1
  have hp : P.pair.flip P.tail P.x₁ = 1 := P.point
  rw [ha, map_add, map_zsmul, hp,
    zsmul_eq_mul, Int.cast_id, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat,
    show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]

theorem coeff_rational (hh : 1 ≤ h) (x : I) : P.coeff (res x) = 0 := by
  obtain ⟨y, hy⟩ := P.xi_rational x
  change (P.pair (P.xi (res x)) P.tail : ZMod 2) = 0
  rw [hy, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using P.even_pair hh y

end DegreePairing

/-- 分裂体上の補題 4 と旗の塔の幾何学的入力。
`u, w` はそれぞれ c₁², c₂ を ℤ/8 に還元した像。 -/
structure Data (C : Type) [AddCommGroup C] (u w : C) where
  flag : Flag
  start : 3 ≤ flag.height 0
  integral : GroupData
  /-- 射影束公式で得る旗への引き戻し。 -/
  toFlag : integral →+ flag.level 6
  toFlagInj : Function.Injective toFlag
  split : GroupData
  res : integral →+ split
  /-- 有限分裂体からの移送と制限の合成。 -/
  transfer : split →+ integral
  degree : ℤ
  degreePos : 0 < degree
  transfer_res : ∀ x, transfer (res x) = degree • x
  c₁sq : integral
  c₂ : integral
  e₂ : split
  double : res c₂ = (2 : ℤ) • e₂
  /-- ℤ₍₂₎ 上の基底による表示で奇数の分母を払う。 -/
  spanOdd : ∀ x : split, ∃ d m n : ℤ, Odd d ∧ d • x = m • res c₁sq + n • e₂
  pairing : DegreePairing integral split res e₂ (flag.height 0)
  reduce : integral →+ C
  onto : Function.Surjective reduce
  kill8 : ∀ x : C, (8 : ℤ) • x = 0
  first : reduce c₁sq = u
  second : reduce c₂ = w

namespace Data

variable {C : Type} [AddCommGroup C] {u w : C} (D : Data C u w)

/-- 分裂後の e₂ 係数を法 2 で読む。 -/
def coeff : D.split →+ ZMod 2 := D.pairing.coeff

theorem coeff_e₂ : D.coeff D.e₂ = 1 := D.pairing.coeff_e₂

theorem coeff_rational (x : D.integral) : D.coeff (D.res x) = 0 :=
  D.pairing.coeff_rational (le_trans (by decide : 1 ≤ 3) D.start) x

theorem integralFree : NoTorsion D.integral :=
  (D.flag.free D.start 6 (by decide)).of_embedding D.toFlag D.toFlagInj

/-- 補題 7 の前半。 -/
theorem restriction_injective : Function.Injective D.res := by
  intro x y h
  apply sub_eq_zero.mp
  apply D.integralFree D.degree D.degreePos.ne'
  rw [← D.transfer_res, map_sub, h, sub_self, map_zero]

/-- 局所化の段階。還元する前に整係数の群で有理性を使う。 -/
theorem oddMultiple (x : D.integral) :
    ∃ d m n : ℤ, Odd d ∧ d • x = m • D.c₁sq + n • D.c₂ := by
  obtain ⟨d, m, n, hd, he⟩ := D.spanOdd (D.res x)
  have hn : (n : ZMod 2) = 0 := by
    have hc := congrArg D.coeff he
    rw [map_add, map_zsmul, map_zsmul, map_zsmul, D.coeff_rational,
      D.coeff_rational, D.coeff_e₂, smul_zero, smul_zero, zero_add, zsmul_eq_mul,
      mul_one] at hc
    exact hc.symm
  have hdvd : (2 : ℤ) ∣ n := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp hn
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨d, m, k, hd, D.restriction_injective ?_⟩
  rw [map_zsmul, he, map_add, map_zsmul, map_zsmul, D.double, hk,
    mul_comm (2 : ℤ) k, mul_zsmul]

/-- 奇数の二乗は 8 を法として 1。 -/
theorem oddSquare {d : ℤ} (hd : Odd d) : ∃ k : ℤ, d * d = 1 + 8 * k := by
  obtain ⟨r, rfl⟩ := hd
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self r
  refine ⟨k, ?_⟩
  calc
    _ = 1 + 4 * (r * (r + 1)) := by ring
    _ = 1 + 8 * k := by rw [hk]; ring

/-- 補題 7 の後半。法 8 の制限写像の単射性は使わない。 -/
theorem generate (D : Data C u w) (x : C) : ∃ m n : ℤ, x = m • u + n • w := by
  obtain ⟨y, rfl⟩ := D.onto x
  obtain ⟨d, m, n, hd, h⟩ := D.oddMultiple y
  obtain ⟨k, hk⟩ := oddSquare hd
  have hred := congrArg D.reduce h
  rw [map_add, map_zsmul, map_zsmul, map_zsmul, D.first, D.second] at hred
  refine ⟨d * m, d * n, ?_⟩
  calc
    D.reduce y = (d * d) • D.reduce y := by
      rw [hk, add_zsmul, one_zsmul, mul_comm (8 : ℤ) k, mul_zsmul, D.kill8,
        smul_zero, add_zero]
    _ = _ := by rw [mul_zsmul, hred, smul_add, mul_zsmul, mul_zsmul]

end Data
end H4.Chow
end

/-! ## Steenrod -/
section
/-!
# §4.1 のスティーンロッド演算と §5 の二つの旗

命題 5 のうち n = 4, d = 7 の場合を扱う。Sqᵏ は余次元を k 増やす演算。
幾何学的な入力は構造体の各成分。以下の計算は整係数のリフトで行う。
とくに法 4 の式から法 2 の式への移行は、分裂後の整係数 Chow 群でのみ行う。
-/

namespace H4.Steenrod

section Cartan
variable {S : Type} [CommRing S]

/-- Hⁱ × aᵢ に Cartan の公式を適用し、ℓₖ₋₁ と交わらせて押し出す。
    i + r = k − 1 の項だけが残る。外側の 2 はこの和には含めない。 -/
def cartan (a : ℕ → S) (sq : ℕ → S → S) (k : ℕ) : S :=
  ∑ i ∈ Finset.range 5, ∑ r ∈ Finset.range (k+1),
    if i + r + 1 = k then (i.choose r : S) * sq (k-r) (a i) else 0

/-- 上端 k=5。積 i+i′=4 の順序を区別する。 -/
def squarePart (a : ℕ → S) : S :=
  ∑ i ∈ Finset.range 5, a i * a (4-i)

/-- 不安定性と最上位演算の二乗公式を使い、各行を計算する。 -/
theorem cartan_rows (a : ℕ → S) (sq : ℕ → S → S)
    (instab : ∀ i k, i ≤ 4 → 5-i < k → sq k (a i) = 0)
    (top : sq 3 (a 2) = a 2 ^ 2) :
    cartan a sq 1 = sq 1 (a 0) ∧
    cartan a sq 2 = sq 2 (a 1) ∧
    cartan a sq 3 = sq 2 (a 1) + a 2 ^ 2 ∧
    cartan a sq 4 = 2 * a 2 ^ 2 := by
  have h := instab 3 4 (by decide) (by decide)
  simp [cartan, Finset.sum_range_succ, Nat.choose, h, top]

theorem squarePart_eq (a : ℕ → S) :
    squarePart a = 2 * (a 0 * a 4 + a 1 * a 3) + a 2 ^ 2 := by
  simp [squarePart, Finset.sum_range_succ]
  ring

/-- k=3,4 の中央項の係数は 2(1+2)=6。k=5 の係数 2 と合わせて 8 になる。 -/
theorem middle_cancellation (a : ℕ → S) (sq : ℕ → S → S)
    (instab : ∀ i k, i ≤ 4 → 5-i < k → sq k (a i) = 0)
    (top : sq 3 (a 2) = a 2 ^ 2) :
    2 * (cartan a sq 1 + cartan a sq 2 + cartan a sq 3 + cartan a sq 4 + squarePart a) =
    2 * sq 1 (a 0) + 4 * (sq 2 (a 1) + 2 * a 2 ^ 2 + a 0 * a 4 + a 1 * a 3) := by
  obtain ⟨h1, h2, h3, h4⟩ := cartan_rows a sq instab top
  rw [h1, h2, h3, h4, squarePart_eq]
  ring

/-- 整係数の代表元を変えても二乗は法 4 で不変。 -/
theorem lift_square (x y : S) :
    (x + 2*y)^2 = x^2 + 4 * (x*y + y^2) := by ring

end Cartan


/-- 分裂後の積空間の整係数 Chow 環 T で必要な式。
    H は X から引き戻した超平面類。π は V への押し出し。 -/
structure Split (S : Type) [CommRing S] where
  T : Type
  [ringT : CommRing T]
  H : T
  pull : S →+* T
  π : T →+ S
  /-- 射影公式と dim X=8, deg H⁸=2。 -/
  projection : ∀ (m : ℕ) (x : S), π (H^m * pull x) = if m = 8 then 2*x else 0
  /-- 分裂二次超曲面における H⁵,…,H⁸ の 2 可除性。 -/
  plane : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∃ L : T, H^(9-k) = 2*L

attribute [instance] Split.ringT

namespace Split
variable {S : Type} [CommRing S] (X : Split S)

/-- 式 (4) で ℓ₄,ℓ₃ の項を引いた後の積空間上のリフト。 -/
def polynomial (a : ℕ → S) : X.T :=
  ∑ i ∈ Finset.range 5, X.H^i * X.pull (a i)

/-- 積空間での Cartan 展開。Sqʳ(Hⁱ)=binom(i,r)Hⁱ⁺ʳ。 -/
def expansion (a : ℕ → S) (sq : ℕ → S → S) (k : ℕ) : X.T :=
  ∑ i ∈ Finset.range 5, ∑ r ∈ Finset.range (k+1),
    X.H^(i+r) * X.pull ((i.choose r : S) * sq (k-r) (a i))

theorem project_cartan (a : ℕ → S) (sq : ℕ → S → S) (k : ℕ) (lo : 1 ≤ k)
    (hi : k ≤ 4) (y : X.T) :
    ∃ z : S, X.π (X.H^(9-k) * (X.expansion a sq k + 2*y)) =
      2 * cartan a sq k + 4*z := by
  obtain ⟨L,hL⟩ := X.plane k lo hi
  have err : X.H^(9-k) * (2*y) = 4 * (L*y) := by rw [hL]; ring
  refine ⟨X.π (L*y), ?_⟩
  have hn : X.π (4 * (L*y)) = 4 * X.π (L*y) := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul X.π 4 (L*y)
  rw [mul_add, err, map_add, hn]
  congr 1
  simp only [expansion, cartan, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_assoc, ← pow_add, X.projection]
  have eq : 9-k + (i+r) = 8 ↔ i+r+1=k := by omega
  rw [if_congr eq rfl rfl]
  split <;> simp

theorem project_square (a : ℕ → S) (y : X.T) :
    ∃ z : S, X.π (X.H^4 * (X.polynomial a + 2*y)^2) =
      2 * squarePart a + 4*z := by
  let v := X.polynomial a * y + y^2
  refine ⟨X.π (X.H^4 * v), ?_⟩
  have hn : X.π (4 * (X.H^4 * v)) = 4 * X.π (X.H^4 * v) := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul X.π 4 (X.H^4 * v)
  rw [lift_square, mul_add, mul_left_comm (X.H^4) 4, map_add, hn]
  congr 1
  simp only [polynomial, pow_two, Finset.mul_sum, Finset.sum_mul, map_sum,
    squarePart]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [Finset.sum_eq_single_of_mem (4-i) (Finset.mem_range.mpr (by omega))]
  · rw [mul_mul_mul_comm _ _ (X.H^i), ← map_mul, ← mul_assoc, ← pow_add, ← pow_add,
        X.projection, if_pos (by omega), mul_comm (a (4-i))]
  · intro j _ hne
    rw [mul_mul_mul_comm _ _ (X.H^i), ← map_mul, ← mul_assoc, ← pow_add, ← pow_add,
        X.projection, if_neg (by omega)]

end Split

/-- 分裂後の積空間の法 2 の Chow 環と各 Sqʳ の基本性質。
    S と X.T は整係数、M は X.T / 2 に対応する。
    超平面の冪についての二項係数公式は以下で証明する。 -/
structure Operations {S : Type} [CommRing S] (X : Split S) where
  M : Type
  [ringM : CommRing M]
  [char : CharP M 2]
  red : X.T →+* M
  ker : ∀ y, red y = 0 → ∃ z, y = 2*z
  Sq : ℕ → M →+ M
  zeroOp : ∀ x, Sq 0 x = x
  unit : ∀ r, Sq (r+1) 1 = 0
  divisor : Sq 1 (red X.H) = (red X.H)^2
  unstable : ∀ r, Sq (r+2) (red X.H) = 0
  cartan : ∀ k x y, Sq k (x*y) = ∑ r ∈ Finset.range (k+1), Sq r x * Sq (k-r) y

attribute [instance] Operations.ringM Operations.char

namespace Operations
variable {S : Type} [CommRing S] {X : Split S} (o : Operations X)

theorem recurrence (r : ℕ) (y : o.M) :
    o.Sq (r+1) (o.red X.H * y) =
      o.red X.H * o.Sq (r+1) y + (o.red X.H)^2 * o.Sq r y := by
  rw [o.cartan, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [o.unstable, zero_mul, Finset.sum_const_zero, o.zeroOp, o.divisor,
    Nat.sub_zero, Nat.succ_sub_succ_eq_sub, zero_add]
  exact add_comm _ _

/-- EKM, Example 61.16。余次元を r 上げる演算を用いる。 -/
theorem hyperplane (i r : ℕ) :
    o.Sq r ((o.red X.H)^i) = (i.choose r : o.M) * (o.red X.H)^(i+r) := by
  induction i generalizing r with
  | zero =>
    cases r with
    | zero => simp [o.zeroOp]
    | succ r => simp [o.unit]
  | succ i ih =>
    cases r with
    | zero => simp [o.zeroOp]
    | succ r =>
      rw [pow_succ' _ i, o.recurrence, ih, ih, Nat.choose_succ_succ, Nat.cast_add,
        show i+1+(r+1) = i+r+2 by omega, show i+(r+1) = i+r+1 by omega,
        pow_succ _ (i+r), pow_add _ (i+r) 2]
      ring

/-- 式 (4) で b=β=0 の場合。加法性、Cartan の公式、自然性と上の
    二項係数公式から、積空間の整係数リフトに残る誤差が 2 の倍数と分かる。 -/
theorem lift_expansion (a : ℕ → S) (sq : ℕ → S → S) (k : ℕ) (sk : X.T)
    (naturality : ∀ i, i < 5 → ∀ j, o.Sq j (o.red (X.pull (a i))) =
        o.red (X.pull (sq j (a i))))
    (lift : o.red sk = o.Sq k (o.red (X.polynomial a))) :
    ∃ y : X.T, sk = X.expansion a sq k + 2*y := by
  have he : o.red (sk - X.expansion a sq k) = 0 := by
    rw [map_sub, sub_eq_zero, lift]
    simp only [Split.polynomial, Split.expansion, map_sum, map_mul, map_pow, map_natCast]
    apply Finset.sum_congr rfl
    intro i hi
    rw [o.cartan]
    apply Finset.sum_congr rfl
    intro r _
    rw [o.hyperplane, naturality i (Finset.mem_range.mp hi)]
    ring
  obtain ⟨z,hz⟩ := o.ker _ he
  exact ⟨z, by rw [← hz,add_sub_cancel]⟩

end Operations


/-- d=7。仮想束 −TP の総 Chern 類 (1+H)⁻⁹ の第 0〜7 係数はすべて奇数。 -/
theorem tangent_parity : ∀ i : Fin 8, Nat.choose (8+i.val) i.val % 2 = 1 := by
  decide +kernel

/-- U は基礎体上の CH⁶(V)、S は分裂後の整係数 Chow 環。
    aᵢ は式 (4) で b=β=0 とした際の代表元。sq はその像の演算値の
    整係数リフトで、零および上端では指定の代表元を選ぶ。
    push k は prᵥ*(H^(9-k) sₖ)。 -/
structure SectionData (U S : Type) [AddCommGroup U] [CommRing S] where
  res : U →+ S
  a : ℕ → S
  sq : ℕ → S → S
  push : ℕ → U
  mod2 : Type
  [groupMod : AddCommGroup mod2]
  reduce : U →+ mod2
  ker2 : ∀ b, reduce b = 0 → ∃ y, b = y+y
  sectionSq : ℕ → mod2
  instab : ∀ i k, i ≤ 4 → 5-i < k → sq k (a i) = 0
  top : sq 3 (a 2) = a 2 ^ 2
  sectionInstab : ∀ k : ℕ, (5:ℤ) - 7 < (k:ℤ) → sectionSq k = 0
  /-- 切断の相対接束による補正を含む法 2 の押し出し公式。
      余次元 8−k の係数を (1+H)^(-9) から読む。 -/
  pushforward : sectionSq 8 = ∑ k ∈ Finset.range 9,
    (Nat.choose (8+(8-k)) (8-k) % 2) • reduce (push k)
  /-- k > 5 では不安定性により零のリフトを選ぶ。 -/
  above : ∀ k, 5 < k → k ≤ 8 → push k = 0
  dimZero : push 0 = 0
  X : Split S
  /-- sₖ の分裂後の像。 -/
  sk : ℕ → X.T
  /-- 基底変換と押し出しの両立。 -/
  baseChange : ∀ k, k ≤ 5 → res (push k) = X.π (X.H^(9-k) * sk k)
  op : Operations X
  naturality : ∀ i, i < 5 → ∀ j, op.Sq j (op.red (X.pull (a i))) =
    op.red (X.pull (sq j (a i)))
  lift : ∀ k, 1 ≤ k → k ≤ 4 →
    op.red (sk k) = op.Sq k (op.red (X.polynomial a))
  /-- 最高次演算 s₅ は α の整係数リフトの二乗を選ぶ。 -/
  squareLift : ∃ y : X.T, sk 5 = (X.polynomial a + 2*y)^2
  /-- 2 倍写像の単射性。基礎体上には仮定しない。 -/
  torsionFree : ∀ x y : S, 2 * x = 2 * y → x = y

attribute [instance] SectionData.groupMod

namespace SectionData
variable {U S : Type} [AddCommGroup U] [CommRing S] (D : SectionData U S)

def B : U := D.push 0 + D.push 1 + D.push 2 + D.push 3 + D.push 4 + D.push 5

theorem even_B : ∃ b : U, D.B = b + b := by
  apply D.ker2
  have h := D.pushforward
  rw [D.sectionInstab 8 (by decide)] at h
  have ht (k : ℕ) (lo : 1 ≤ k) : Nat.choose (8+(8-k)) (8-k) % 2 = 1 :=
    tangent_parity ⟨8-k, by omega⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ht 1 (by decide),ht 2 (by decide),ht 3 (by decide),ht 4 (by decide),
    ht 5 (by decide), D.above 6 (by decide) (by decide),
    D.above 7 (by decide) (by decide),D.above 8 (by decide) (by decide),
    D.dimZero,map_zero,smul_zero,one_smul,add_zero] at h
  simpa only [B,map_add,D.dimZero,map_zero,zero_add] using h.symm

theorem splitCartan (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 4) : ∃ y : S,
    D.res (D.push k) = 2 * cartan D.a D.sq k + 4*y := by
  obtain ⟨y,hy⟩ := D.op.lift_expansion D.a D.sq k (D.sk k) D.naturality (D.lift k lo hi)
  rw [D.baseChange k (by omega), hy]
  exact D.X.project_cartan D.a D.sq k lo hi y

theorem splitSquare : ∃ y : S, D.res (D.push 5) = 2 * squarePart D.a + 4*y := by
  obtain ⟨y,hy⟩ := D.squareLift
  rw [D.baseChange 5 (by decide), hy]
  exact D.X.project_square D.a y

theorem split_B : ∃ y : S, D.res D.B = 2 * D.sq 1 (D.a 0) + 4 * y := by
  obtain ⟨y₁,h₁⟩ := D.splitCartan 1 (by decide) (by decide)
  obtain ⟨y₂,h₂⟩ := D.splitCartan 2 (by decide) (by decide)
  obtain ⟨y₃,h₃⟩ := D.splitCartan 3 (by decide) (by decide)
  obtain ⟨y₄,h₄⟩ := D.splitCartan 4 (by decide) (by decide)
  obtain ⟨y₅,h₅⟩ := D.splitSquare
  refine ⟨y₁ + y₂ + y₃ + y₄ + y₅ +
    (D.sq 2 (D.a 1) + 2 * D.a 2 ^ 2 + D.a 0 * D.a 4 + D.a 1 * D.a 3), ?_⟩
  simp only [B, D.dimZero, zero_add, map_add, h₁, h₂, h₃, h₄, h₅]
  linear_combination middle_cancellation D.a D.sq D.instab D.top

/-- 式 (4) の低次元の二項を消したときの Sq¹(e) の有理性。 -/
theorem descent : ∃ b : U, ∃ z : S, D.sq 1 (D.a 0) = D.res b + 2 * z := by
  obtain ⟨b,hb⟩ := D.even_B
  obtain ⟨y,hy⟩ := D.split_B
  rw [hb, map_add] at hy
  refine ⟨b, -y, D.torsionFree _ _ ?_⟩
  linear_combination -hy

/-- Wu の公式と法束の第一 Chern 類からの矛盾。
    a₀=e₅、c=c₁、余次元 6。基礎体からの像は法 2 で零だが
    c₁e₅ は二因子からなる分裂基底の元。 -/
theorem obstruction (c : S)
    (wu : ∃ z : S, D.sq 1 (D.a 0) = (5*c - 4*c) * D.a 0 + 2*z)
    (imageZero : ∀ b : U, ∃ z : S, D.res b = 2*z)
    (basis : ¬ ∃ z : S, c * D.a 0 = 2*z) : False := by
  obtain ⟨b,z,hz⟩ := D.descent
  obtain ⟨w,hw⟩ := wu
  obtain ⟨v,hv⟩ := imageZero b
  apply basis
  refine ⟨v + z - w, ?_⟩
  linear_combination hz + hv - hw

end SectionData

/-- §4、第二因子上の台の議論。b は ℓ₃ × 1 の係数。
    β は ℓ₄ × β における c₁ の係数（分裂後の余次元 1 は一次元）。
    剰余類の係数はすべて法 2 でとる。 -/
structure Support where
  b : ZMod 2
  beta : ZMod 2
  /-- CH⁵(X_M) の生成元 H⁵ について、分裂後の ℓ₃ 係数をとる。 -/
  generic : ℤ →+ ZMod 2
  cyclic : ∃ m : ℤ, b = generic m
  splitPower : generic 1 = 0
  /-- 局所化後に現れる有限個の素因子とその係数。 -/
  T : Type
  divisors : Finset T
  degree : T → ZMod 2
  divisorClass : T → ZMod 2
  localized : beta = ∑ t ∈ divisors, degree t * divisorClass t
  hyperbolic : T → Prop
  splits : T → Prop
  middlePlane : ∀ t ∈ divisors, degree t ≠ 0 → hyperbolic t
  clifford : ∀ t ∈ divisors, hyperbolic t → splits t
  /-- J の射影束公式による展開で、ξ⁰, ξ¹ の係数は W 上の有理な余次元 2, 1 の類。 -/
  ratW : ℕ → ZMod 2 → Prop
  Wvanish : ∀ i, 1 ≤ i → i ≤ 2 → ∀ x, ratW i x → x = 0
  p0 : ZMod 2
  p1 : ZMod 2
  p2 : ZMod 2
  conicLift : ∀ t ∈ divisors, splits t →
    ∃ x y z : ZMod 2, ratW 2 x ∧ ratW 1 y ∧ divisorClass t = p0*x + p1*y + p2*z
  /-- f_* ξ² = c₁² f_*1 = 0。 -/
  projection : p2 = 0

theorem Support.clean (D : Support) : D.b = 0 ∧ D.beta = 0 := by
  constructor
  · obtain ⟨m,hm⟩ := D.cyclic
    have h1 : m • (1:ℤ) = m := by simp
    rw [hm, ← h1, map_zsmul, D.splitPower, smul_zero]
  · rw [D.localized]
    apply Finset.sum_eq_zero
    intro t ht
    by_cases he : D.degree t = 0
    · rw [he, zero_mul]
    obtain ⟨x,y,z,hx,hy,hj⟩ := D.conicLift t ht (D.clifford t ht (D.middlePlane t ht he))
    rw [hj, D.Wvanish 2 (by decide) (by decide) x hx,
      D.Wvanish 1 (by decide) (by decide) y hy, D.projection]
    simp

/-- §4 の分裂基底と Wu の公式の幾何学的入力。母体の次元は 9、
    固定した直線を含む部分の母体の次元は 7。 -/
structure WuData (U S : Type) [AddCommGroup U] [CommRing S] extends SectionData U S where
  c : S
  wu : ∃ z : S, sq 1 (a 0) = ((9-3-1 : ℕ)*c - (7-2-1 : ℕ)*c) * a 0 + 2*z
  /-- 補題 4。h=4 のため、余次元 6 で許されるのは c の冪だけ。 -/
  onlyPower : ∀ b : U, ∃ (m : ℤ) (z : S), res b = m * c^6 + 2*z
  /-- 式 (1) の n=4 の場合。 -/
  nilpotent : ∃ z : S, c^4 = 2*z
  basis : ¬ ∃ z : S, c * a 0 = 2*z

theorem WuData.impossible {U S : Type} [AddCommGroup U] [CommRing S] (D : WuData U S) :
    False := by
  apply D.toSectionData.obstruction D.c _ _ D.basis
  · obtain ⟨z,h⟩ := D.wu
    refine ⟨z, ?_⟩
    simpa using h
  · intro b
    obtain ⟨m,z,h⟩ := D.onlyPower b
    obtain ⟨v,hv⟩ := D.nilpotent
    refine ⟨m * D.c^2 * v + z, ?_⟩
    rw [h]
    linear_combination (m : S) * D.c^2 * hv

/-- 最後の段の幾何学的入力。P=Ch⁵(X×V)、G=Ch⁵(V_{F(X)})。
    共通の分裂後の各類に一つずつ整係数リフトを選んで lift に記録する。
    このため a₀ にも同じ代表元を用いることができる。 -/
structure LastStep where
  U : Type
  S : Type
  [groupU : AddCommGroup U]
  [ringS : CommRing S]
  P : Type
  G : Type
  generic : P → G
  onto : Function.Surjective generic
  lift : G → S
  e : S
  c : S
  res : U →+ S
  sq : ℕ → S → S
  a : P → ℕ → S
  constantTerm : ∀ α, a α 0 = lift (generic α)
  b : P → ZMod 2
  beta : P → ZMod 2
  /-- 符号付き判別式が自明で C₀(ψ) の一成分が D と同型。 -/
  cliffordPartner : Prop
  /-- §4 の局所化と二次曲線の議論。α の定数項を e₅ に限定しない。 -/
  support : cliffordPartner → ∀ α : P, ∃ T : Support, T.b = b α ∧ T.beta = beta α
  /-- 任意の α について、余分な二項が消えたときの交叉と押し出しの公式。 -/
  formulas : ∀ α : P, b α = 0 → beta α = 0 →
    ∃ D : SectionData U S, D.res = res ∧ D.sq = sq ∧ D.a = a α
  wu : ∃ z : S, sq 1 e = ((9-3-1 : ℕ)*c - (7-2-1 : ℕ)*c) * e + 2*z
  onlyPower : ∀ b : U, ∃ (m : ℤ) (z : S), res b = m * c^6 + 2*z
  nilpotent : ∃ z : S, c^4 = 2*z
  basis : ¬ ∃ z : S, c * e = 2*z

attribute [instance] LastStep.groupU LastStep.ringS

/-- 一般点への制限の全射性から α を選び、台の計算で二項を消す。
    §4.1 の計算を使って Sq¹(e) の有理性と分裂基底との矛盾を得る。 -/
theorem LastStep.exclude (L : LastStep) (partner : L.cliffordPartner) :
    ¬ ∃ x : L.G, L.lift x = L.e := by
  rintro ⟨x,hx⟩
  obtain ⟨α,hα⟩ := L.onto x
  obtain ⟨T,hb,hβ⟩ := L.support partner α
  obtain ⟨b0,β0⟩ := T.clean
  obtain ⟨D,hr,hs,ha⟩ := L.formulas α (hb.symm.trans b0) (hβ.symm.trans β0)
  have h₀ : D.a 0 = L.e := by rw [ha, L.constantTerm, hα, hx]
  let W : WuData L.U L.S :=
    { toSectionData := D
      c := L.c
      wu := by rw [hs, h₀]; exact L.wu
      onlyPower := by rw [hr]; exact L.onlyPower
      nilpotent := L.nilpotent
      basis := by rw [h₀]; exact L.basis }
  exact W.impossible

/-- §5, N=7, i=3。指数はすべて 2 を底とする対数。
    K は s の旗のみ、q は q の旗のみ、s は q の旗に続く s の旗を表す。
    special r j は二つの旗の積の関数体上で、q の固定 r 次元部分空間を
    含むという条件を課した後の eⱼ の有理性。 -/
structure TwoFlags where
  rationalE5 : Prop
  K : ℕ → ℕ
  q : ℕ → ℕ
  s : ℕ → ℕ
  initial : 6 ≤ q 0
  Kstart : K 0 = q 0
  Kstep : ∀ r, r < 4 → IndexReduction.Reduction (16-2*r) (K r) (K (r+1))
  qStep : ∀ r, r < 3 → IndexReduction.Reduction (15-2*r) (q r) (q (r+1))
  qDegree : q 3 ≤ 4
  sStart : s 0 = q 3
  sStep : ∀ r, r < 3 → IndexReduction.Reduction (16-2*r) (s r) (s (r+1))
  special : ℕ → ℕ → Prop
  baseChange : rationalE5 → special 0 5
  restrictLine : ∀ r j, r < 3 → 2 ≤ j → j ≤ 7-r → special r j → special (r+1) j
  /-- 補題 4 で許される添字。 -/
  specialBound : ∀ j, 2 ≤ j → j ≤ 5 → special 3 j → s 4 + 2 ≤ j
  last : LastStep
  /-- 指数低下時にのみ必要になる Clifford 代数の比較。 -/
  comparison : s 3 = 4 → s 4 < 4 → last.cliffordPartner
  /-- 最後の段の有理性は、分裂後の像が e₅ になる類の存在を意味する。 -/
  realize : special 3 5 → ∃ x : last.G, last.lift x = last.e

namespace TwoFlags

variable (h : TwoFlags)

theorem Khalf (r : ℕ) (hr : r < 4) : h.K r ≤ h.K (r+1) + 1 :=
  (h.Kstep r hr).half

theorem Kkeep (r : ℕ) (hr : r < 4) : 2*h.K r + 3 ≤ 16 - 2*r → h.K (r+1) = h.K r :=
  (h.Kstep r hr).keep

theorem qHalf (r : ℕ) (hr : r < 3) : h.q r ≤ h.q (r+1) + 1 :=
  (h.qStep r hr).half

theorem qKeep (r : ℕ) (hr : r < 3) : 2*h.q r + 3 ≤ 15 - 2*r → h.q (r+1) = h.q r :=
  (h.qStep r hr).keep

theorem sKeep (r : ℕ) (hr : r < 3) : 2*h.s r + 3 ≤ 16 - 2*r → h.s (r+1) = h.s r :=
  (h.sStep r hr).keep

/-- s の四段の旗の上で ind ≥ 2³。 -/
theorem kBound : 3 ≤ h.K 4 := by
  have a := h.initial
  have b := h.Kstart
  have c := h.Khalf 0 (by decide)
  have d := h.Khalf 1 (by decide)
  have e := h.Khalf 2 (by decide)
  have f := h.Khalf 3 (by decide)
  have g := h.Kkeep 0 (by decide)
  simp only [Nat.reduceAdd] at *
  omega

/-- q の三段の旗の末尾で残る 9 変数の形式は最大指数。 -/
theorem qIndex : h.q 3 = 4 := by
  have a := h.initial
  have b := h.qHalf 0 (by decide)
  have c := h.qHalf 1 (by decide)
  have d := h.qHalf 2 (by decide)
  have e := h.qKeep 0 (by decide)
  have f := h.qDegree
  simp only [Nat.reduceAdd] at *
  omega

/-- s のうち 16,14,12 変数の三段で最大指数が保たれる。 -/
theorem beforeLast : h.s 3 = 4 := by
  have a := h.sStart.trans h.qIndex
  have b := h.sKeep 0 (by decide)
  have c := h.sKeep 1 (by decide)
  have d := h.sKeep 2 (by decide)
  simp only [Nat.reduceAdd] at *
  omega

/-- 10 変数の最後の段で命題 5 を適用する。 -/
theorem exclude : ¬ h.rationalE5 := by
  intro he
  have h₀ := h.baseChange he
  have h₁ := h.restrictLine 0 5 (by decide) (by decide) (by decide) h₀
  have h₂ := h.restrictLine 1 5 (by decide) (by decide) (by decide) h₁
  have h₃ := h.restrictLine 2 5 (by decide) (by decide) (by decide) h₂
  have hb := h.specialBound 5 (by decide) (by decide) h₃
  exact h.last.exclude (h.comparison h.beforeLast (by omega)) (h.realize h₃)

end TwoFlags

/-- §3 補題 4 の基底の添字 (d,J) は c₁ᵈ ∏_{j∈J} eⱼ に対応。 -/
abbrev Index := ℕ × Finset ℕ

def special5 : Index := (0, {5})
def power5 : Index := (5, ∅)

/-- 余次元 5 と指数制約を同時に課すと許される単項式は二つだけ。 -/
theorem TwoFlags.shape (h : TwoFlags) (p : Index)
    (degree : p.1 + ∑ j ∈ p.2, j = 5)
    (allowed : ∀ j ∈ p.2, h.K 4 + 2 ≤ j) :
    p = power5 ∨ p = special5 := by
  rcases p with ⟨d,J⟩
  change d + ∑ j ∈ J, j = 5 at degree
  have bound := h.kBound
  have five : ∀ j ∈ J, j = 5 := by
    intro j hj
    have lo := allowed j hj
    have hi : j ≤ ∑ k ∈ J, k :=
      Finset.single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hj
    omega
  rcases Finset.eq_empty_or_nonempty J with hJ | ⟨j,hj⟩
  · subst J
    simp at degree
    exact Or.inl (by rw [degree]; rfl)
  · have hj5 := five j hj
    subst j
    have hJ := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj,five⟩
    subst J
    simp at degree
    exact Or.inr (by rw [degree]; rfl)

/-- γ : G を (2,v) で還元した類の係数。A は分裂後の Ch⁵、
    rational は K 上の有理な類の部分群。係数 0 と 1 の作用を場合分けし、
    二元体の加群構造を別途仮定しない。 -/
structure Coordinates (h : TwoFlags) (G : Type) where
  A : Type
  [groupA : AddCommGroup A]
  rational : AddSubgroup A
  basis : Index → A
  indices : Finset Index
  hasE5 : special5 ∈ indices
  degree : ∀ p ∈ indices, p.1 + ∑ j ∈ p.2, j = 5
  coeff : G → Index → ZMod 2
  expansion : ∀ x, (∑ p ∈ indices, if coeff x p = 0 then 0 else basis p) ∈ rational
  /-- 補題 4、各単項式の特殊類の添字制約。 -/
  allowed : ∀ x p, p ∈ indices → coeff x p ≠ 0 → ∀ j ∈ p.2, h.K 4 + 2 ≤ j
  rationalPower : basis power5 ∈ rational
  identify : basis special5 ∈ rational → h.rationalE5

attribute [instance] Coordinates.groupA

def Coordinates.e5 {h : TwoFlags} {G : Type} (D : Coordinates h G) (x : G) : ZMod 2 :=
  D.coeff x special5

/-- §5 補題 6、§8.2 B で必要な e₅ 係数の消滅。 -/
theorem TwoFlags.parity (h : TwoFlags) {G : Type} (D : Coordinates h G) (x : G) :
    D.e5 x = 0 := by
  unfold Coordinates.e5
  by_contra he
  apply h.exclude
  apply D.identify
  let f : Index → D.A := fun p => if D.coeff x p = 0 then 0 else D.basis p
  have rest : (∑ p ∈ D.indices.erase special5, f p) ∈ D.rational := by
    apply D.rational.sum_mem
    intro p hp
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
    change (if D.coeff x p = 0 then 0 else D.basis p) ∈ D.rational
    split
    · exact D.rational.zero_mem
    · rename_i hn
      have hshape := (h.shape p (D.degree p hm) (D.allowed x p hm hn)).resolve_right hne
      rw [hshape]
      exact D.rationalPower
  have all : (∑ p ∈ D.indices, f p) ∈ D.rational := D.expansion x
  rw [← Finset.sum_erase_add D.indices f D.hasE5] at all
  have e : f special5 ∈ D.rational := by
    simpa only [add_sub_cancel_left] using D.rational.sub_mem all rest
  simpa only [f, if_neg he] using e

end H4.Steenrod
end

/-! ## Rational -/
section
/-!
# Proposition 9, m = 15. Steps A and B

All three fields are compared in the same split theory. The subgroup
degree i models homogeneous classes of codimension i. Only nonnegative
degrees needed in the proof are indexed here. Height is log₂ ind C₀(q).
-/
namespace H4

structure Stage (s : Split) where
  A : Theory
  height : ℕ
  degree : ℕ → AddSubgroup A
  res : A →+* s.A
  res_v : res A.v = s.A.v
  shift : ∀ i y, y ∈ degree (i+3) → A.v * y ∈ degree i
  c₁sq : A
  c₂ : A
  c₅ : A
  mem₁ : c₁sq ∈ degree 2
  mem₂ : c₂ ∈ degree 2
  mem₅ : c₅ ∈ degree 5
  res₁ : res c₁sq = s.C₁ ^ 2
  res₂ : res c₂ = s.C 2
  res₅ : res c₅ = s.C 5

namespace Stage
variable {s : Split} (L : Stage s)

def I : Prop := 6 ≤ L.height
def H : Prop := ∀ w ∈ L.degree 2, s.lambda8 (L.res w) = 0
def triple : L.A →+ R := s.single.comp L.res.toAddMonoidHom

/-- The degree-two specialization and the input to Lemma 7. The kernel
condition is one direction of A/(v) ≅ CH(−; ℤ/8) in this degree. -/
structure Reduction where
  ch : Chow.GroupData
  red : L.A →+ ch
  kernel : ∀ x ∈ L.degree 2, red x = 0 → ∃ y ∈ L.degree 5, x = L.A.v * y
  data : 3 ≤ L.height → Chow.Data ch (red L.c₁sq) (red L.c₂)

def low (m n : ℤ) : L.A := m • L.c₁sq + n • L.c₂

theorem low_zero (m n : ℤ) : s.lambda8 (L.res (L.low m n)) = 0 := by
  rw [low, map_add, map_zsmul, map_zsmul, L.res₁, L.res₂,
    map_add, map_zsmul, map_zsmul, s.low₁, s.low₂, smul_zero, smul_zero, zero_add]

/-- (8). L is K or F(X). -/
theorem eq8 (D : L.Reduction) (hi : 3 ≤ L.height) (w : L.A) (hw : w ∈ L.degree 2) :
    ∃ m n : ℤ, ∃ γ ∈ L.degree 5, w = L.low m n + L.A.v * γ := by
  obtain ⟨m,n,h⟩ := (D.data hi).generate (D.red w)
  have hlow : L.low m n ∈ L.degree 2 :=
    (L.degree 2).add_mem ((L.degree 2).zsmul_mem L.mem₁ _) ((L.degree 2).zsmul_mem L.mem₂ _)
  have hr : D.red (w - L.low m n) = 0 := by
    rw [map_sub, low, map_add, map_zsmul, map_zsmul, h, sub_self]
  obtain ⟨γ,hγ,hv⟩ := D.kernel _ ((L.degree 2).sub_mem hw hlow) hr
  exact ⟨m,n,γ,hγ, by rw [← hv, add_sub_cancel]⟩

theorem remainder (D : L.Reduction) (hi : 3 ≤ L.height) (w : L.A) (hw : w ∈ L.degree 2) :
    ∃ γ ∈ L.degree 5, s.lambda8 (L.res w) = s.lambda8 (s.A.v * L.res γ) := by
  obtain ⟨m,n,γ,hγ,e⟩ := L.eq8 D hi w hw
  refine ⟨γ,hγ,?_⟩
  rw [e, map_add, map_mul, L.res_v, map_add, L.low_zero, zero_add]

/-- Comparison between the mod-(2,v) Chow coordinates and the split A-basis.
At degree 5 the sole special class not multiplied by v is E₅. -/
structure FlagInput where
  flags : Steenrod.TwoFlags
  heightEq : L.height = flags.K 4
  coords : Steenrod.Coordinates flags ↥(L.degree 5)
  compatible : ∀ x : L.degree 5, R.modTwo (L.triple x.val) = coords.e5 x

theorem e5_zero (B : L.FlagInput) (γ : L.A) (hγ : γ ∈ L.degree 5) :
    R.modTwo (s.single (L.res γ)) = 0 :=
  (B.compatible ⟨γ,hγ⟩).trans (B.flags.parity B.coords _)

/-- (9) as an equality in ℤ/4, without division in ℤ/8. -/
theorem eq9 (D : L.Reduction) (B : L.FlagInput) (w : L.A) (hw : w ∈ L.degree 2) :
    down (s.lambda8 (L.res w)) = 0 := by
  have hi : 3 ≤ L.height := B.heightEq.symm ▸ B.flags.kBound
  obtain ⟨γ,hγ,he⟩ := L.remainder D hi w hw
  rw [he, Split.lambda8, AddMonoidHom.comp_apply, s.single_v]
  exact R.flag_value _ (L.e5_zero B γ hγ)

/-- The eight triples in the kernel are realized under (H). -/
theorem exact_image (h : L.H) (r : R) :
    (∃ w ∈ L.degree 2, L.triple w = r) ↔ R.detector r = 0 := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact h w hw
  · intro hr
    let m := (r.b.val : ℤ) - 2 * r.c.val
    let n := (r.c.val : ℤ)
    have hc : L.triple L.c₂ = 2 + R.v := by
      change s.single (L.res L.c₂) = _
      rw [L.res₂, s.single_C₂]
    have hv : L.triple (L.A.v * L.c₅) = R.v * (2 + R.v) := by
      change s.single (L.res (L.A.v * L.c₅)) = _
      rw [map_mul, L.res_v, L.res₅, s.single_v, s.single_C₅]
    refine ⟨m • L.c₂ + n • (L.A.v * L.c₅), (L.degree 2).add_mem
      ((L.degree 2).zsmul_mem L.mem₂ m) ((L.degree 2).zsmul_mem (L.shift 2 _ L.mem₅) n), ?_⟩
    rw [map_add, map_zsmul, map_zsmul, hc, hv]
    exact (R.kernel_normal r hr).symm

/-- Every lift with odd E₈ coefficient contradicts H. -/
theorem no_odd_E8 (h : L.H) (t : L.A) (ht : t ∈ L.degree 8)
    (odd : R.modTwo (L.triple t) = 1) : False := by
  have hz := h _ (L.shift 2 _ (L.shift 5 t ht))
  rw [map_mul L.res, map_mul L.res, L.res_v, ← mul_assoc, ← sq, Split.lambda8,
    AddMonoidHom.comp_apply, s.single_v_sq,
    R.twice_v_of_modTwo (s.single (L.res t)) odd, R.detected] at hz
  exact (by decide : (4 : Z8) ≠ 0) hz

/-- The incidence construction for an isotropic line is the required geometric input. -/
theorem anisotropic (h : L.H) {isotropic : Prop}
    (point : isotropic → ∃ t ∈ L.degree 8, L.res t = s.E 8) : ¬ isotropic := by
  intro hi
  obtain ⟨t,ht,he⟩ := point hi
  apply L.no_odd_E8 h t ht
  change R.modTwo (s.single (L.res t)) = 1
  rw [he, s.single_E (i:=8) (by decide) (by decide), map_one]

end Stage
end H4
end

/-! ## Initial -/
section
/-!
# §8.1. The initial value
The geometric generation hypothesis is imposed on the reductions of
Chern monomials only. The argument lifts through degrees 2, 5, 8.
-/

namespace H4
namespace Split

/-- Positive-index Chern monomials graded by weight. -/
inductive Word (s : Split) : ℕ → s.A → Prop where
  | unit : Word s 0 1
  | first {d x} : Word s d x → Word s (d+1) (s.C₁ * x)
  | higher {d x} (i : ℕ) (hi : 2 ≤ i) : Word s d x → Word s (d+i) (s.C i * x)

variable {s : Split}

theorem Word.classify {d : ℕ} {x : s.A} (w : Word s d x) :
    x = s.C₁^d ∨
    (∃ i k, 2 ≤ i ∧ k+i = d ∧ x = s.C₁^k * s.C i) ∨
    (∃ i j, 2 ≤ i ∧ 2 ≤ j ∧ i+j ≤ d ∧ ∃ y, x = s.C i * s.C j * y) := by
  induction w with
  | unit => exact Or.inl (pow_zero _).symm
  | @first d x w ih =>
    rcases ih with rfl | ⟨i,k,h,e,rfl⟩ | ⟨i,j,hi,hj,h,y,rfl⟩
    · exact Or.inl (pow_succ' _ _).symm
    · exact Or.inr (Or.inl ⟨i,k+1,h,by omega,by rw [pow_succ', mul_assoc]⟩)
    · exact Or.inr (Or.inr ⟨i,j,hi,hj,by omega,s.C₁*y,by ring⟩)
  | @higher d x i hi w ih =>
    rcases ih with rfl | ⟨j,k,hj,e,rfl⟩ | ⟨j,l,hj,hl,h,y,rfl⟩
    · exact Or.inr (Or.inl ⟨i,d,hi,rfl,mul_comm _ _⟩)
    · exact Or.inr (Or.inr ⟨i,j,hi,hj,by omega,s.C₁^k,by ring⟩)
    · exact Or.inr (Or.inr ⟨j,l,hj,hl,by omega,s.C i*y,by ring⟩)

variable (s : Split)

/-- (6) including the endpoint convention for the second term. -/
theorem chern (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 8) :
    s.C i = 2*s.E i + s.A.v * (if i ≤ 5 then s.E (i+3) else 0) := by
  by_cases h : i ≤ 5
  · have e := s.Q.section_formula (8-i) (by omega) (by omega)
    rw [show 13 - (8-i) = 5+i by omega, show 8-i-3 = 8-(i+3) by omega] at e
    rw [if_pos h, C, e, map_add, map_add, s.corr_v, two_mul]
    rfl
  · have e := s.Q.section_short (8-i) (by omega) (by omega)
    rw [show 13 - (8-i) = 5+i by omega] at e
    rw [if_neg h, C, e, map_add, mul_zero, add_zero, two_mul]
    rfl

theorem kill_two (x y z t : s.A) :
    s.A.v * ((2*x+s.A.v*y) * (2*z+s.A.v*t)) = 0 := by
  linear_combination x*z*s.A.four + (x*t+y*z)*s.A.twice + y*t*s.A.nil

theorem kill_one (x y : s.A) : s.A.v ^ 2 * (2*x+s.A.v*y) = 0 := by
  linear_combination x*s.A.twice + y*s.A.nil

/-- The split monomials with a C₁ factor used at weight 5 have length ≤ 5.
The last input is the lift of c₁⁷ = 0 modulo (2,v). -/
structure BasisFacts : Prop where
  pure : s.single (s.C₁^5) = 0
  mixed : ∀ i k, 2 ≤ i → i ≤ 8 → 1 ≤ k → k ≤ 3 → s.single (s.C₁^k * s.E i) = 0
  nil : ∃ x y, s.C₁^7 = 2*x + s.A.v * y

theorem weight2 {x : s.A} (w : s.Word 2 x) : s.lambda8 x = 0 := by
  rcases w.classify with rfl | ⟨i,k,lo,h,rfl⟩ | ⟨i,j,hi,hj,h,_⟩
  · exact s.low₁
  · have : i = 2 := by omega
    have hk : k = 0 := by omega
    rw [this,hk,pow_zero,one_mul,s.low₂]
  · omega

theorem weight5 (b : s.BasisFacts) {x : s.A} (w : s.Word 5 x) :
    s.lambda8 (s.A.v * x) = 0 := by
  rcases w.classify with rfl | ⟨i,k,lo,h,rfl⟩ | ⟨i,j,hi,hj,h,y,rfl⟩
  · rw [lambda8, AddMonoidHom.comp_apply, s.single_v, b.pure, mul_zero, map_zero]
  · by_cases hk : k = 0
    · rw [hk, pow_zero, one_mul, show i = 5 by omega, lambda8,
        AddMonoidHom.comp_apply, s.single_v, s.single_C₅, R.killed_vC₅]
    · have he : s.single (s.C₁^k * s.C i) = 0 := by
        rw [s.chern i lo (by omega), if_pos (by omega), mul_add,
          mul_left_comm _ 2, mul_left_comm _ s.A.v, two_mul, map_add, map_add, s.single_v,
          b.mixed i k lo (by omega) (by omega) (by omega),
          b.mixed (i+3) k (by omega) (by omega) (by omega) (by omega)]
        simp
      rw [lambda8, AddMonoidHom.comp_apply, s.single_v, he, mul_zero, map_zero]
  · rw [← mul_assoc, s.chern i hi (by omega), s.chern j hj (by omega),
      s.kill_two, zero_mul, map_zero]

theorem weight8 (b : s.BasisFacts) {x : s.A} (w : s.Word 8 x) :
    s.lambda8 (s.A.v^2 * x) = 0 := by
  rcases w.classify with rfl | ⟨i,k,lo,h,rfl⟩ | ⟨i,j,hi,hj,h,y,rfl⟩
  · obtain ⟨a,c,h⟩ := b.nil
    rw [pow_succ s.C₁ 7, h, ← mul_assoc, s.kill_one, zero_mul, map_zero]
  · rw [mul_comm (s.C₁^k), ← mul_assoc, s.chern i lo (by omega),
      s.kill_one, zero_mul, map_zero]
  · rw [← mul_assoc, ← mul_assoc, s.chern i hi (by omega), s.kill_one,
      zero_mul, zero_mul, map_zero]
end Split

namespace Stage
variable {s : Split} (F : Stage s)

/-- Lifts of the Chern monomials in a single degree, with their integral span. -/
def monomials (d : ℕ) : Set F.A := {x | x ∈ F.degree d ∧ s.Word d (F.res x)}
def span (d : ℕ) : AddSubgroup F.A := AddSubgroup.closure (F.monomials d)

theorem span_mem {d : ℕ} {x : F.A} (hx : x ∈ F.span d) : x ∈ F.degree d := by
  have h : F.span d ≤ F.degree d :=
    (AddSubgroup.closure_le _).mpr (fun _ h => h.1)
  exact h hx

/-- The image condition is on Chow groups only. It is used for d = 2,5,8.
The reduction map on total cohomology is understood to include degree projection. -/
structure Initial where
  basis : s.BasisFacts
  ch : ℕ → Chow.GroupData
  red : ∀ d, F.A →+ ch d
  generated : ∀ d, d = 2 ∨ d = 5 ∨ d = 8 → ∀ x : ch d, x ∈ (F.span d).map (red d)
  ker : ∀ d, ∀ x ∈ F.degree d, red d x = 0 → ∃ y ∈ F.degree (d+3), x = F.A.v * y

theorem Initial.decompose {F : Stage s} (D : F.Initial)
    {d : ℕ} (hd : d = 2 ∨ d = 5 ∨ d = 8) {x : F.A} (hx : x ∈ F.degree d) :
    ∃ a ∈ F.span d, ∃ y ∈ F.degree (d+3), x = a + F.A.v * y := by
  obtain ⟨a,ha,he⟩ := D.generated d hd (D.red d x)
  obtain ⟨y,hy,h⟩ := D.ker d (x-a) ((F.degree d).sub_mem hx (F.span_mem ha))
    (by rw [map_sub,he,sub_self])
  exact ⟨a,ha,y,hy,by rw [← h, add_sub_cancel]⟩

theorem vanish_span (d : ℕ) (t : s.A)
    (h : ∀ a, s.Word d a → s.lambda8 (t * a) = 0) (x : F.A) (hx : x ∈ F.span d) :
    s.lambda8 (t * F.res x) = 0 := by
  unfold span at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact h _ hx.2
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add F.res, mul_add, map_add, ihx, ihy, zero_add]
  | neg x _ ih => rw [map_neg F.res, mul_neg, map_neg, ih, neg_zero]

theorem initial_H (D : F.Initial) : F.H := by
  intro w hw
  obtain ⟨a,ha,g,hg,h₁⟩ := D.decompose (d:=2) (by decide) hw
  obtain ⟨b,hb,t,ht,h₂⟩ := D.decompose (d:=5) (by decide) hg
  obtain ⟨c,hc,r,_,h₃⟩ := D.decompose (d:=8) (by decide) ht
  have low := F.vanish_span 2 1 (fun x h => by rw [one_mul]; exact s.weight2 h) a ha
  rw [one_mul] at low
  have mid := F.vanish_span 5 s.A.v (fun _ => s.weight5 D.basis) b hb
  have top := F.vanish_span 8 (s.A.v^2) (fun _ => s.weight8 D.basis) c hc
  have e : F.res w = F.res a + s.A.v * F.res b + s.A.v^2 * F.res c := by
    rw [h₁,h₂,h₃]
    simp only [map_mul, map_add, F.res_v]
    linear_combination F.res r * s.A.nil
  rw [e,map_add,map_add,low,mid,top,zero_add,zero_add]

end Stage
end H4
end

/-! ## Projection -/
section
/-!
# Proposition 9 C. Restriction to the point and to the projective 3-space

The first-line map is a genuine dominant morphism of integral schemes.
Only functoriality on its three relevant fibre products is required.
For the pushforwards, the hypotheses are the separate base change,
composition and projection identities. The equation (10) is a conclusion.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

namespace H4
open Generic

/-- T = A*(X × V), L = A*(V_{F(X)}), K = A*(V_K).
Y is the flag variety and f takes the first line. -/
structure Triangle (T L K : Theory) where
  S : Scheme.{0}
  X : Scheme.{0}
  Y : Scheme.{0}
  V : Scheme.{0}
  [intX : IsIntegral X]
  [intY : IsIntegral Y]
  f : Y ⟶ X
  [dom : IsDominant f]
  base : X ⟶ S
  v₀ : V ⟶ S
  flag : LinearFlag Y.functionField
  /-- Identify K-points of the quadric lying on the plane with morphisms.
      This field is a map on points, not a construction of a closed immersion. -/
  planePoint : Projective3 Y.functionField → (Spec Y.functionField ⟶ X)
  firstLine : ∀ a, flag.plane a = flag.x → planePoint a = point f
  genericPull : (pullback (eta X ≫ base) v₀ ⟶ pullback base v₀) → (T →+ L)
  changePull : (pullback (point f ≫ base) v₀ ⟶ pullback (eta X ≫ base) v₀) → (L →+ K)
  pointPull : (pullback (point f ≫ base) v₀ ⟶ pullback base v₀) → (T →+ K)
  functorial : ∀ a b x, pointPull (a ≫ b) x = changePull a (genericPull b x)

attribute [instance] Triangle.intX Triangle.intY Triangle.dom

namespace Triangle
variable {T L K : Theory} (d : Triangle T L K)

def generic : T →+ L := d.genericPull (slice d.base d.v₀ (eta d.X))
def atPoint : T →+ K := d.pointPull (slice d.base d.v₀ (point d.f))
def toFlag : L →+ K := d.changePull (changeField d.f d.base d.v₀)

theorem first_point : ∃ a, d.flag.plane a = d.flag.x ∧ d.planePoint a = point d.f := by
  obtain ⟨a,ha⟩ := d.flag.first_mem
  exact ⟨a,ha,d.firstLine a ha⟩

theorem restriction (α : T) : d.atPoint α = d.toFlag (d.generic α) := by
  unfold atPoint toFlag generic
  rw [← slice_factor d.f d.base d.v₀, d.functorial]
end Triangle

/-- Reduction to Chow groups and passage to the degree-5 component. -/
structure Specialization (T L : Theory) (f : T →+ L)
    (degS : AddSubgroup T) (degT : AddSubgroup L) where
  C : Chow.GroupData
  D : Chow.GroupData
  reduceS : T →+ C
  reduceT : L →+ D
  restrict : C →+ D
  commute : ∀ t, reduceT (f t) = restrict (reduceS t)
  onto : Function.Surjective reduceS
  closure : Function.Surjective restrict
  exactV : ∀ y, reduceT y = 0 → ∃ z, y = L.v * z
  scalar : ∀ t, f (T.v * t) = L.v * f t
  component : T →+ T
  homogeneous : ∀ t, component t ∈ degS
  graded : ∀ t, f t ∈ degT → f (component t) = f t

theorem Specialization.spread {T L : Theory} {f : T →+ L}
    {ds : AddSubgroup T} {dt : AddSubgroup L} (d : Specialization T L f ds dt)
    (γ : L) (hγ : γ ∈ dt) : ∃ α ∈ ds, f α = γ := by
  have hn : ∀ y : L, L.v * (L.v * (L.v * y)) = 0 := by
    intro y
    rw [← mul_assoc, ← mul_assoc, ← sq, ← pow_succ, L.nil, zero_mul]
  let d' : Lift T L f := Lift.ofChow (AddMonoidHom.mulLeft T.v) (AddMonoidHom.mulLeft L.v)
    d.scalar hn d.reduceS d.reduceT d.restrict d.commute d.onto d.closure d.exactV
  obtain ⟨a, ha⟩ := d'.surj γ
  exact ⟨d.component a, d.homogeneous a, (d.graded a (ha.symm ▸ hγ)).trans ha⟩

/-- For j : Z × V ↪ X × V over the splitting field. B and U are the two
product rings. c = pr_X^*[Z]. The last two fields express j_*1 and
pr_{V*} ∘ j_* on the restriction of an unsplit class. -/
structure Inclusion (T B A : Theory) (baseChange : T →+* B)
    (push : B →+ A) (c : B) (result : T → A) where
  U : Theory
  pull : B →+* U
  embed : U →+ B
  fundamental : embed 1 = c
  projection : ∀ x y, embed (pull x * y) = x * embed y
  compose : ∀ α, push (embed (pull (baseChange α))) = result α

theorem Inclusion.pair {T B A : Theory} {bc : T →+* B} {push : B →+ A}
    {c : B} {result : T → A} (j : Inclusion T B A bc push c result) (α : T) :
    push (c * bc α) = result α := by
  have hj := j.projection (bc α) 1
  rw [mul_one, j.fundamental] at hj
  rw [mul_comm, ← hj, j.compose]

/-- F, L and K record the base field, the quadric function field and
the flag function field, respectively. -/
structure Projection {s : Split} (F L K : Stage s) where
  X : Quadric 14
  T : Theory
  deg : ℕ → AddSubgroup T
  H : T
  mulH : ∀ i t, t ∈ deg i → H * t ∈ deg (i+1)
  pr : T →+ F.A
  prDeg : ∀ i t, t ∈ deg (i+14) → pr t ∈ F.degree i
  tri : Triangle T L.A K.A
  spec : Specialization T L.A tri.generic (deg 5) (L.degree 5)
  extension : ∀ y, K.res (tri.toFlag y) = L.res y
  PT : Theory
  pDeg : ℕ → AddSubgroup PT
  onPlane : T →+ PT
  pullDeg : ∀ i t, t ∈ deg i → onPlane t ∈ pDeg i
  prP : PT →+ K.A
  planeDeg : ∀ i t, t ∈ pDeg (i+3) → prP t ∈ K.degree i
  B : Theory
  bc : T →+* B
  pullX : X.Q →+* B
  bcH : bc H = pullX X.H
  push : B →+ s.A
  baseChange : ∀ t, F.res (pr t) = push (bc t)
  coeff : ∀ b, push (pullX X.Q.v * b) = s.A.v * push b
  P₃ : Inclusion T B s.A bc push (pullX (X.plane 3)) (fun a => K.res (prP (onPlane a)))
  /-- At a point on the K-plane representing the first-line morphism,
      the pushforward along the point slice evaluates the restriction there. -/
  x : ∀ a, tri.planePoint a = point tri.f →
    Inclusion T B s.A bc push (pullX (X.plane 0)) (fun t => K.res (tri.atPoint t))

namespace Projection
variable {s : Split} {F L K : Stage s} (p : Projection F L K)

def z (α : p.T) : F.A := p.pr (p.H^11 * α)
def u (α : p.T) : K.A := p.prP (p.onPlane α)

theorem degree_power (n : ℕ) (α : p.T) (hα : α ∈ p.deg 5) :
    p.H^n * α ∈ p.deg (5+n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact p.mulH (5+n) _ ih

theorem z_deg (α : p.T) (hα : α ∈ p.deg 5) : p.z α ∈ F.degree 2 :=
  p.prDeg 2 _ (p.degree_power 11 α hα)

theorem u_deg (α : p.T) (hα : α ∈ p.deg 5) : p.u α ∈ K.degree 2 :=
  p.planeDeg 2 _ (p.pullDeg 5 _ hα)

/-- (10) for any representative. First base change, then the split
linear section identity, then the two projection formulas. -/
theorem eq10_of_lift (α : p.T) (γ : L.A) (h : p.tri.generic α = γ) :
    F.res (p.z α) = K.res (p.u α) + K.res (p.u α) + s.A.v * L.res γ := by
  have hp : p.push (p.pullX (p.X.plane 3) * p.bc α) = K.res (p.u α) := p.P₃.pair α
  have hx : p.push (p.pullX (p.X.plane 0) * p.bc α) = L.res γ := by
    obtain ⟨a,_,ha⟩ := p.tri.first_point
    rw [(p.x a ha).pair, p.tri.restriction, h, p.extension]
  rw [z, p.baseChange, map_mul p.bc, map_pow, p.bcH, ← map_pow p.pullX,
    p.X.eleven, map_add, map_add, map_mul p.pullX, add_mul, add_mul, mul_assoc,
    map_add, map_add, hp, p.coeff, hx]

include p in
/-- Spreading out, producing both rational classes in their stated degrees. -/
theorem eq10 (γ : L.A) (hγ : γ ∈ L.degree 5) :
    ∃ z ∈ F.degree 2, ∃ u ∈ K.degree 2,
      F.res z = K.res u + K.res u + s.A.v * L.res γ := by
  obtain ⟨α,hα,h⟩ := p.spec.spread γ hγ
  exact ⟨p.z α, p.z_deg α hα, p.u α, p.u_deg α hα, p.eq10_of_lift α γ h⟩

end Projection
end H4
end
end

/-! ## Preservation -/
section
/-! # §8.2. Preservation of (I) and (H) for m = 15, and finite iteration. -/
namespace H4

/-- A step links the common splitting theory, the two flags, and the geometric
input over F, L = F(X) and K. No field below is (8), (9), (10) or the
preservation assertion. The index bound on F is supplied at use time. -/
structure Step {s : Split} (F L : Stage s) where
  K : Stage s
  onFlag : K.Reduction
  onGeneric : L.Reduction
  flagData : F.I → K.FlagInput
  first : ∀ hi, (flagData hi).flags.K 0 = F.height
  next : ∀ hi, (flagData hi).flags.K 1 = L.height
  projection : Projection F L K

namespace Stage
variable {s : Split} (F : Stage s)

/-- Degree-two triples, over the given field. -/
def image : Set R := { r | ∃ x ∈ F.degree 2, F.triple x = r }

theorem triple_C₂ : F.triple F.c₂ = D.A := by
  change s.single (F.res F.c₂) = _
  rw [F.res₂,s.single_C₂]
  rfl

theorem triple_v (x : F.A) : F.triple (F.A.v * x) = R.v * F.triple x := by
  change s.single (F.res (F.A.v * x)) = _
  rw [map_mul,F.res_v,s.single_v]
  rfl

theorem triple_low (m n : ℤ) : F.triple (F.low m n) = n • D.A := by
  have h : F.triple F.c₁sq = 0 := by
    change s.single (F.res F.c₁sq) = 0
    rw [F.res₁,s.square_coord]
  rw [low,map_add,map_zsmul,map_zsmul,h,smul_zero,zero_add,F.triple_C₂]

/-- A correction by C₂ lives in degree 2 over the very same field. -/
theorem correct {z w : R} (hz : z ∈ F.image) (k : ℤ) (e : w = z + k • D.A) :
    w ∈ F.image := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨x + k • F.c₂, (F.degree 2).add_mem hx ((F.degree 2).zsmul_mem F.mem₂ _),
    by rw [map_add,map_zsmul,F.triple_C₂,e]⟩

theorem H_iff : F.H ↔ ∀ r ∈ F.image, R.detector r = 0 := by
  constructor
  · rintro h r ⟨x,hx,rfl⟩
    exact h x hx
  · intro h x hx
    exact h _ ⟨x,hx,rfl⟩

end Stage

namespace Step
variable {s : Split} {F L : Stage s} (d : Step F L)

include d in
theorem height_rule (hi : F.I) : D.Index F.height L.height := by
  let b := d.flagData hi
  have h₀ : b.flags.K 0 = F.height := d.first hi
  have h₁ : b.flags.K 1 = L.height := d.next hi
  rw [← h₀, ← h₁]
  exact ⟨b.flags.Khalf 0 (by decide), b.flags.Kkeep 0 (by decide)⟩

include d in
theorem index (hi : F.I) : L.I := (d.height_rule hi).lower hi

include d in
/-- The only bridge to the coefficient calculation. We use all three
proved intermediate equations. No preservation or vanishing over F is used. -/
theorem edge (hi : F.I) (r : R) (hr : r ∈ L.image) :
    ∃ z ∈ F.image, D.Edge z r := by
  obtain ⟨w,hw,rfl⟩ := hr
  obtain ⟨m,n,γ,hγ,hwγ⟩ := L.eq8 d.onGeneric
    (le_trans (by decide : 3 ≤ 6) (d.index hi)) w hw
  obtain ⟨z,hz,u,hu,he⟩ := d.projection.eq10 γ hγ
  refine ⟨F.triple z, ⟨z,hz,rfl⟩, n,L.triple γ,d.K.triple u,?_,?_,?_⟩
  · rw [hwγ,map_add,L.triple_low,L.triple_v]
  · exact d.K.eq9 d.onFlag (d.flagData hi) u hu
  · change s.single (F.res z) = _
    rw [he,map_add,map_add,s.single_v]
    rfl

include d in
/-- The entire image descends, even if the initial (H) fails. -/
theorem descend (hi : F.I) : L.image ⊆ F.image := by
  intro w hw
  obtain ⟨z,hz,e⟩ := d.edge hi w hw
  obtain ⟨k,hk⟩ := e.correct
  exact F.correct hz k hk

include d in
theorem preserve_H (hi : F.I) (h : F.H) : L.H :=
  L.H_iff.mpr (fun r hr => F.H_iff.mp h r (d.descend hi hr))

include d in
theorem proposition9 (hi : F.I) (h : F.H) : L.I ∧ L.H :=
  ⟨d.index hi, d.preserve_H hi h⟩
end Step

/-- Each adjacent pair may use its own splitting theory. At a junction
only the height and the image of the three coordinates need to agree. -/
inductive LocalTower (i : ℕ) (S : Set R) : ℕ → ℕ → Set R → Prop where
  | base : LocalTower i S 0 i S
  | extend {n : ℕ} {s : Split} {F L : Stage s}
      (prev : LocalTower i S n F.height F.image) (d : Step F L) :
      LocalTower i S (n+1) L.height L.image

namespace LocalTower
variable {i j n : ℕ} {S T : Set R} (t : LocalTower i S n j T)

include t in
theorem paths (hi : 6 ≤ i) :
    6 ≤ j ∧ ∀ w ∈ T, ∃ z ∈ S, D.Path n z w := by
  induction t with
  | base => exact ⟨hi,fun w hw => ⟨w,hw,.nil _⟩⟩
  | @extend n s F L _ d ih =>
    refine ⟨d.index ih.1,?_⟩
    intro w hw
    obtain ⟨y,hy,e⟩ := d.edge ih.1 w hw
    obtain ⟨z,hz,p⟩ := ih.2 y hy
    refine ⟨z,hz,?_⟩
    exact D.Path.snoc p e

include t in
theorem reaches (hi : 6 ≤ i) (h : ∀ r ∈ S, R.detector r = 0) :
    ∀ w ∈ T, D.reachable n j w := by
  induction t with
  | base => exact fun w hw => ⟨hi,(D.start_iff _).mpr (h w hw)⟩
  | @extend n s F L prev d ih =>
    intro w hw
    have hF := (prev.paths hi).1
    obtain ⟨z,hz,e⟩ := d.edge hF w hw
    exact ⟨F.height,z,ih z hz,d.height_rule hF,e⟩

include t in
theorem preserve (hi : 6 ≤ i) (h : ∀ r ∈ S, R.detector r = 0) :
    6 ≤ j ∧ ∀ w ∈ T, R.detector w = 0 := by
  exact ⟨(t.paths hi).1, fun w hw => ((D.finite n j w).mp (t.reaches hi h w hw)).2⟩

end LocalTower

/-- The original tower with one common splitting theory. -/
inductive Tower {s : Split} (F : Stage s) : ℕ → Stage s → Prop where
  | base : Tower F 0 F
  | extend {n : ℕ} {L M : Stage s} (prev : Tower F n L) (step : Step L M) :
      Tower F (n+1) M

namespace Tower
variable {s : Split} {F L : Stage s} {n : ℕ} (t : Tower F n L)

include t in
theorem toLocal : LocalTower F.height F.image n L.height L.image := by
  induction t with
  | base => exact .base
  | extend _ d ih => exact .extend ih d

include t in
theorem descend (hi : F.I) : L.I ∧ L.image ⊆ F.image := by
  obtain ⟨bound,path⟩ := t.toLocal.paths hi
  refine ⟨bound,?_⟩
  intro w hw
  obtain ⟨z,hz,p⟩ := path w hw
  obtain ⟨k,hk⟩ := p.correct
  exact F.correct hz k hk

include t in
theorem preserve (hi : F.I) (h : F.H) : L.I ∧ L.H := by
  have q := t.toLocal.preserve hi (F.H_iff.mp h)
  exact ⟨q.1,L.H_iff.mpr q.2⟩

include t in
theorem exact_image (hi : F.I) (h : F.H) :
    L.image = F.image ∧ L.image = {r : R | R.detector r = 0} := by
  have hL := (t.preserve hi h).2
  have eL : L.image = {r : R | R.detector r = 0} := Set.ext (L.exact_image hL)
  have eF : F.image = {r : R | R.detector r = 0} := Set.ext (F.exact_image h)
  exact ⟨eL.trans eF.symm,eL⟩

end Tower
end H4
end

/-! ## Endpoint -/
section
/-!
# From a nonzero isotropic vector to a rational incidence class

The endpoint uses the actual mathlib predicate QuadraticMap.Anisotropic.
The geometric hypotheses link the projective points to classes on Q(q)
and identify the incidence map after base change.
-/

namespace H4

abbrev Form15 (k : Type) [Field k] := QuadraticForm k (Fin 15 → k)

variable {k : Type} [Field k] {s : Split}

def QuadricPoint (q : Form15 k) :=
  {p : Projectivization k (Fin 15 → k) // ∀ y ∈ p.submodule, q y = 0}

def fromVector (q : Form15 k) (x : Fin 15 → k) (hx : x ≠ 0) (h : q x = 0) :
    QuadricPoint q := by
  refine ⟨Projectivization.mk k x hx, ?_⟩
  intro y hy
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hy
  obtain ⟨a,rfl⟩ := hy
  rw [q.map_smul, h, smul_zero]

/-- The class of a point is in codimension 13. The flag projects to V
with relative dimension 5. Pullback along the other projection is
already included in incidence. -/
structure Incidence (L : Stage s) (q : Form15 k) where
  Q : Theory
  degree : ℕ → AddSubgroup Q
  pt : QuadricPoint q → Q
  ptDeg : ∀ p, pt p ∈ degree 13
  res : Q →+* s.Q.Q
  resPt : ∀ p, res (pt p) = s.Q.plane 0
  incidence : Q →+ L.A
  graded : ∀ d x, x ∈ degree (d+5) → incidence x ∈ L.degree d
  baseChange : ∀ x, L.res (incidence x) = s.corr (res x)

theorem Incidence.anisotropic {L : Stage s} {q : Form15 k} (D : Incidence L q) (h : L.H) :
    q.Anisotropic := by
  intro x hx
  by_contra hn
  let p := fromVector q x hn hx
  apply L.no_odd_E8 h _ (D.graded 8 _ (D.ptDeg p))
  change R.modTwo (s.single (L.res (D.incidence (D.pt p)))) = 1
  rw [D.baseChange, D.resPt, s.plane_coord 0 (by decide), map_one]

/-- Conditional endpoint for the generic branch of the finite-tower
argument, in dimension 15. Concrete realizations of the geometry of
the stages and of the terminal incidence map must still be supplied. -/
theorem finite_tower {F L : Stage s} {n : ℕ} {q : Form15 k}
    (start : F.I) (initial : F.Initial) (tower : Tower F n L)
    (endPoint : Incidence L q) : L.I ∧ L.H ∧ q.Anisotropic := by
  have h := tower.preserve start (F.initial_H initial)
  exact ⟨h.1, h.2, endPoint.anisotropic h.2⟩
end H4
end
