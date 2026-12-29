import H4Base
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Grassmannian
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset

/-! ## CellQuadric -/
section
/-!
# §§7.1–7.2: 分裂二次超曲面の線形切断

周囲の射影空間の環を R[Z]/(Z^(D+2)) で計算する。冪の一次独立性は
零因子の有無によらず係数比較で従う。二次超曲面側には、法 v の Chow 群の局所化、
次数付け、射影公式、因子および線形部分空間の基本類の性質を用いる。
これらは具体的な代数的コボルディズムに対しては別途証明する必要がある。

参考: Geldhauser–Lavrenov–Petrov–Sechin, arXiv:2011.14720, §4.1, Prop. 4.1.
-/

namespace H4

noncomputable section

namespace Ambient

open Polynomial

/-- P^(D+1) の射影束公式の右辺。 -/
def relation (D : ℕ) : Ideal R[X] := Ideal.span {X ^ (D + 2)}
abbrev Ring (D : ℕ) := R[X] ⧸ relation D
def π (D : ℕ) : R[X] →+* Ring D := Ideal.Quotient.mk (relation D)
def c (D : ℕ) : R →+* Ring D := (π D).comp C
def z (D : ℕ) : Ring D := π D X

theorem top (D : ℕ) : z D ^ (D + 2) = 0 := by
  rw [z, ← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton _)

/-- 商での等号は D+1 次以下の係数の一致と同値。 -/
theorem eq_iff (D : ℕ) (p q : R[X]) :
    π D p = π D q ↔ ∀ i < D+2, p.coeff i = q.coeff i := by
  refine (Ideal.Quotient.eq (I := relation D) (x := p) (y := q)).trans ?_
  rw [relation, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [coeff_sub, sub_eq_zero]

theorem coeff_sum_of_inj {ι : Type} [Fintype ι] (e : ι → ℕ)
    (he : Function.Injective e) (a : ι → R) (i : ι) :
    (∑ j, C (a j) * X ^ e j).coeff (e i) = a i := by
  classical
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hji
    exact (coeff_C_mul_X_pow _ _ _).trans
      (if_neg (fun h => hji (he h.symm)))

/-- 任意の相異なる指数での一次独立性。 -/
theorem independent {ι : Type} [Fintype ι] (D : ℕ) (e : ι → ℕ)
    (he : Function.Injective e) (hb : ∀ i, e i < D + 2) :
    Function.Injective (fun a : ι → R => ∑ i, c D (a i) * z D ^ e i) := by
  intro a b h
  have hs : π D (∑ i, C (a i) * X ^ e i) = π D (∑ i, C (b i) * X ^ e i) := by
    simp only [map_sum, map_mul, map_pow]
    exact h
  funext i
  simpa only [coeff_sum_of_inj e he] using (eq_iff D _ _).mp hs (e i) (hb i)

/-- 全ての冪をとると D+2 個の係数と一対一に対応する。 -/
theorem basis (D : ℕ) :
    Function.Bijective (fun a : Fin (D + 2) → R => ∑ i, c D (a i) * z D ^ i.val) := by
  refine ⟨independent D Fin.val Fin.val_injective (fun i => i.isLt), ?_⟩
  intro x
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective x
  let a : Fin (D + 2) → R := fun i => p.coeff i.val
  refine ⟨a, ?_⟩
  have h : π D (∑ i, C (a i) * X ^ i.val) = π D p := by
    apply (eq_iff D _ _).mpr
    intro i hi
    exact coeff_sum_of_inj Fin.val Fin.val_injective a ⟨i, hi⟩
  simp only [map_sum, map_mul, map_pow] at h
  exact h.trans hp

end Ambient

/-- 射影束公式を通じた P^(D+1) の環の同一視。 -/
structure ProjectiveBundle (D : ℕ) where
  P : Theory
  z : P
  repr : P ≃+* Ambient.Ring D
  const : ∀ r, repr (P.coeff r) = Ambient.c D r
  hyper : repr z = Ambient.z D

namespace ProjectiveBundle

section
open Polynomial

/-- 射影束公式による基底と次元による消滅から、商環表示を構成する。 -/
def ofPBF (D : ℕ) (P : Theory) (z : P)
    (htop : z ^ (D + 2) = 0)
    (pbf : Function.Bijective (fun a : Fin (D + 2) → R =>
      ∑ i, P.coeff (a i) * z ^ i.val)) : ProjectiveBundle D := by
  let ev : R[X] →+* P := eval₂RingHom P.coeff z
  have hker : Ambient.relation D ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro a (rfl : a = X ^ (D + 2))
    rw [SetLike.mem_coe, RingHom.mem_ker, map_pow]
    simpa [ev] using htop
  let f : Ambient.Ring D →+* P :=
    Ideal.Quotient.lift _ ev (fun x hx => RingHom.mem_ker.mp (hker hx))
  have hc (r : R) : f (Ambient.c D r) = P.coeff r := by
    change ev (C r) = _
    simp [ev]
  have hz : f (Ambient.z D) = z := by
    change ev X = _
    simp [ev]
  have hbij : Function.Bijective f := by
    apply (Function.Bijective.of_comp_iff f (Ambient.basis D)).mp
    unfold Function.comp
    simp only [map_sum, map_mul, map_pow, hc, hz]
    exact pbf
  exact {
    P := P
    z := z
    repr := (RingEquiv.ofBijective f hbij).symm
    const := fun r => (RingEquiv.symm_apply_eq _).mpr (hc r).symm
    hyper := (RingEquiv.symm_apply_eq _).mpr hz.symm }

end

def canonical (D : ℕ) : ProjectiveBundle D where
  P := ⟨Ambient.Ring D, inferInstance, Ambient.c D⟩
  z := Ambient.z D
  repr := RingEquiv.refl _
  const _ := rfl
  hyper := rfl

variable {D : ℕ} (b : ProjectiveBundle D)

theorem top : b.z ^ (D + 2) = 0 := by
  apply b.repr.injective
  rw [map_pow, map_zero, b.hyper, Ambient.top]

/-- 余次元 D+1−k の線形部分空間に対応する冪は一次独立。 -/
theorem independent :
    Function.Injective (fun a : Fin (D / 2 + 1) → R =>
      ∑ i, b.P.coeff (a i) * b.z ^ (D + 1 - i.val)) := by
  intro a a' h
  apply Ambient.independent D (fun i : Fin (D / 2 + 1) => D + 1 - i.val)
  · intro i j hij
    apply Fin.ext
    change D + 1 - i.val = D + 1 - j.val at hij
    omega
  · intro i
    omega
  · simpa only [map_sum, map_mul, map_pow, b.const, b.hyper] using congrArg b.repr h

end ProjectiveBundle

/-- 係数環 R の作用を用いた有限一次結合。 -/
def combine (Q : Theory) {I : Type} [Fintype I] (u : I → Q) : (I → R) →+ Q :=
  AddMonoidHom.mk' (fun a => ∑ i, Q.coeff (a i) * u i) (by
    intro a b
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib])

theorem combine_apply (Q : Theory) {I : Type} [Fintype I] (u : I → Q) (a : I → R) :
    combine Q u a = ∑ i, Q.coeff (a i) * u i := rfl

theorem combine_v (Q : Theory) {I : Type} [Fintype I] (u : I → Q) (a : I → R) :
    combine Q u (fun i => R.v * a i) = Q.v * combine Q u a := by
  simp only [combine_apply, Theory.v, map_mul, Finset.mul_sum, mul_assoc]

/-- 分裂二次超曲面のセルの添字。中央の次元では一方の族を選ぶ。 -/
abbrev Cell (D : ℕ) := Fin (D / 2 + 1)

/-- 射影空間の法 8 の Chow 群で、各次元から一つずつ取った生成元。
閉部分空間では次元順、補集合の底では余次元順に並べる。 -/
structure PlaneChow (D : ℕ) where
  A : Type
  [group : AddCommGroup A]
  u : Cell D → A
  span : ∀ x, ∃ a : Cell D → ℕ, (∑ i, a i • u i) = x

attribute [instance] PlaneChow.group

/-- Q の極大線形部分空間 W、補集合 U、法 8 の Chow 群の局所化。
分裂二次超曲面では W は射影空間で、U は射影空間上のベクトル束。
ここでの幾何学的入力はそれぞれの生成元、制限と押し出しによる
基本類の対応、局所化の完全性、法 v の特殊化の核である。 -/
structure CellLocalization (D : ℕ) (Q : Theory) (H : Q) (plane : ℕ → Q) where
  B : Type
  [group : AddCommGroup B]
  W : PlaneChow D
  U : PlaneChow D
  red : Q →+ B
  ker : ∀ x, red x = 0 → ∃ t, x = Q.v * t
  res : B →+ U.A
  inc : W.A →+ B
  exactness : ∀ x, res x = 0 → ∃ y, inc y = x
  onOpen : ∀ i : Cell D, res (red (H ^ i.val)) = U.u i
  onClosed : ∀ i : Cell D, inc (W.u i) = red (plane i.val)

attribute [instance] CellLocalization.group

theorem CellLocalization.cells {D : ℕ} {Q : Theory} {H : Q} {plane : ℕ → Q}
    (loc : CellLocalization D Q H plane) (x : Q) :
    ∃ (a b : Cell D → R) (t : Q),
    x = (combine Q (fun i : Cell D => H ^ i.val) a +
      combine Q (fun i : Cell D => plane i.val) b) + Q.v * t := by
  obtain ⟨a, ha⟩ := loc.U.span (loc.res (loc.red x))
  let y := combine Q (fun i : Cell D => H ^ i.val) (fun i => (a i : R))
  have hy : loc.res (loc.red y) = loc.res (loc.red x) := by
    simp only [y, combine_apply, map_natCast, ← nsmul_eq_mul, map_sum,
      map_nsmul, loc.onOpen, ha]
  obtain ⟨w, hw⟩ := loc.exactness (loc.red x - loc.red y)
    (by rw [map_sub, hy, sub_self])
  obtain ⟨b, hb⟩ := loc.W.span w
  let z := combine Q (fun i : Cell D => plane i.val) (fun i => (b i : R))
  have hz : loc.red z = loc.inc w := by
    rw [← hb]
    simp only [z, combine_apply, map_natCast, ← nsmul_eq_mul, map_sum,
      map_nsmul, loc.onClosed]
  obtain ⟨t, ht⟩ := loc.ker (x - (y + z)) (by
    rw [map_sub, map_add, hz, hw, add_sub_cancel, sub_self])
  refine ⟨fun i => (a i : R), fun i => (b i : R), t, ?_⟩
  change x = y + z + Q.v * t
  rw [← ht, add_sub_cancel]

/-- 幾何学から受け取るデータ。線形部分空間での単射性や式 (5) は仮定しない。
p は周囲の射影空間、pull と push は超曲面の包含による写像。
c₁ n は O(n) の第一チャーン類、L k は周囲の k 次元線形部分空間の類。 -/
structure CellQuadric (D : ℕ) where
  Q : Theory
  p : ProjectiveBundle D
  H : Q
  plane : ℕ → Q
  loc : CellLocalization D Q H plane
  degree : ℤ → AddSubgroup Q
  project : ℤ → Q →+ Q
  component : ∀ m n x, x ∈ degree n → project m x = if m = n then x else 0
  one : 1 ∈ degree 0
  mul : ∀ m n x y, x ∈ degree m → y ∈ degree n → x * y ∈ degree (m + n)
  degH : H ∈ degree 1
  degV : Q.v ∈ degree (-3)
  degP : ∀ k, 2*k ≤ D → plane k ∈ degree ((D : ℤ) - k)
  pull : p.P →+* Q
  push : Q →+ p.P
  pullCoeff : ∀ r, pull (p.P.coeff r) = Q.coeff r
  pullH : pull p.z = H
  projection : ∀ x y, push (pull x * y) = x * push y
  c₁ : ℕ → p.P
  c₁_one : c₁ 1 = p.z
  tensor : ∀ m n, c₁ (m + n) = law p.P.v (c₁ m) (c₁ n)
  quadricDivisor : push 1 = c₁ 2
  L : ℕ → p.P
  ambient : L (D + 1) = 1
  cut : ∀ k, k ≤ D → L k = p.z * L (k + 1)
  compose : ∀ k, 2*k ≤ D → push (plane k) = L k

namespace CellQuadric

variable {D : ℕ} (d : CellQuadric D)

/-- 全セルの係数を類に送る写像。 -/
def synth : ((Cell D → R) × (Cell D → R)) →+ d.Q :=
  AddMonoidHom.mk' (fun a =>
    combine d.Q (fun i : Cell D => d.H ^ i.val) a.1 +
    combine d.Q (fun i : Cell D => d.plane i.val) a.2) (by
      intro a b
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel)

/-- §7.1 の三段の持ち上げ。Chow 基底の生成性のみを使う。 -/
theorem generate : Function.Surjective d.synth := by
  let g : ((Cell D → R) × (Cell D → R)) →+ ((Cell D → R) × (Cell D → R)) :=
    AddMonoidHom.mk' (fun p => ((fun i => R.v * p.1 i), (fun i => R.v * p.2 i)))
      (by intro x y; ext <;> simp [mul_add])
  let l : Generic.Lift _ _ d.synth := {
    vS := g
    vT := AddMonoidHom.mulLeft d.Q.v
    comm := by
      intro p
      change combine d.Q (fun i : Cell D => d.H ^ i.val) (fun i => R.v * p.1 i) +
          combine d.Q (fun i : Cell D => d.plane i.val) (fun i => R.v * p.2 i) =
        d.Q.v * (combine d.Q (fun i : Cell D => d.H ^ i.val) p.1 +
          combine d.Q (fun i : Cell D => d.plane i.val) p.2)
      rw [combine_v, combine_v, mul_add]
    nil := by
      intro y
      change d.Q.v * (d.Q.v * (d.Q.v * y)) = 0
      rw [← mul_assoc, ← mul_assoc, ← sq, ← pow_succ, d.Q.nil, zero_mul]
    modV := by
      intro y
      obtain ⟨a, b, t, h⟩ := d.loc.cells y
      exact ⟨(a,b), t, h⟩ }
  exact l.surj

def linear : AddSubgroup d.Q :=
  (combine d.Q (fun i : Cell D => d.plane i.val)).range

theorem plane_mem (k : ℕ) (hk : 2*k ≤ D) : d.plane k ∈ d.linear := by
  let j : Cell D := ⟨k, by omega⟩
  refine AddMonoidHom.mem_range.mpr ⟨fun i => if i = j then 1 else 0, ?_⟩
  rw [combine_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [j]
  · intro i _ hij
    simp [hij]

theorem stable (x : d.Q) (hx : x ∈ d.linear) : d.Q.v * x ∈ d.linear := by
  obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.mp hx
  exact AddMonoidHom.mem_range.mpr ⟨_, combine_v _ _ a⟩

theorem deg_power (i : ℕ) : d.H ^ i ∈ d.degree (i : ℤ) := by
  induction i with
  | zero => simpa using d.one
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ]
    exact d.mul _ _ _ _ ih d.degH

/-- 係数を次数 0, −3, −6 に展開する。 -/
theorem expand (r : R) (x : d.Q) :
    d.Q.coeff r * x = r.a.val • x + r.b.val • (d.Q.v * x) +
      r.c.val • (d.Q.v * (d.Q.v * x)) := by
  conv_lhs => rw [R.expansion r]
  simp only [map_add, map_nsmul, map_one, map_mul, add_mul, smul_mul_assoc,
    one_mul, Theory.v, sq, mul_assoc]

theorem deg_below (m n : ℤ) (x : d.Q) (hx : x ∈ d.degree n)
    (h : n < m) (r : R) : d.project m (d.Q.coeff r * x) = 0 := by
  have h₁ := d.mul _ _ _ _ d.degV hx
  have h₂ := d.mul _ _ _ _ d.degV h₁
  simp only [d.expand, map_add, map_nsmul, d.component _ _ _ hx,
    d.component _ _ _ h₁, d.component _ _ _ h₂,
    if_neg (show m ≠ n by omega), if_neg (show m ≠ -3 + n by omega),
    if_neg (show m ≠ -3 + (-3 + n) by omega), smul_zero, add_zero]

theorem component_mem (m n : ℤ) (x : d.Q) (hx : x ∈ d.degree n)
    (h : x ∈ d.linear) : d.project m x ∈ d.linear := by
  rw [d.component _ _ _ hx]
  split
  · exact h
  · exact d.linear.zero_mem

theorem plane_component (m : ℤ) (i : Cell D) (r : R) :
    d.project m (d.Q.coeff r * d.plane i.val) ∈ d.linear := by
  have hx := d.degP i.val (by omega)
  have h := d.plane_mem i.val (by omega)
  have h₁ := d.mul _ _ _ _ d.degV hx
  have h₂ := d.mul _ _ _ _ d.degV h₁
  simp only [d.expand, map_add, map_nsmul]
  exact d.linear.add_mem (d.linear.add_mem
    (d.linear.nsmul_mem (d.component_mem m _ _ hx h) _)
    (d.linear.nsmul_mem (d.component_mem m _ _ h₁ (d.stable _ h)) _))
    (d.linear.nsmul_mem (d.component_mem m _ _ h₂ (d.stable _ (d.stable _ h))) _)

/-- 半次元を超える任意の斉次類には超平面の冪の項が残らない。 -/
theorem high_degree (m : ℤ) (h : (D : ℤ) < 2*m) (x : d.Q)
    (hx : x ∈ d.degree m) : x ∈ d.linear := by
  obtain ⟨⟨a, b⟩, hs⟩ := d.generate x
  change combine d.Q (fun i : Cell D => d.H ^ i.val) a +
    combine d.Q (fun i : Cell D => d.plane i.val) b = x at hs
  have hproj : d.project m x = x := by rw [d.component _ _ _ hx, if_pos rfl]
  rw [← hproj, ← hs, combine_apply, combine_apply, map_add, map_sum, map_sum]
  have hzero : (∑ i : Cell D, d.project m (d.Q.coeff (a i) * d.H ^ i.val)) = 0 :=
    Finset.sum_eq_zero fun i _ => d.deg_below _ _ _ (d.deg_power i.val) (by omega) _
  rw [hzero, zero_add]
  exact d.linear.sum_mem fun i _ => d.plane_component m i (b i)

theorem high (m : ℕ) (h : D < 2*m) : d.H ^ m ∈ d.linear :=
  d.high_degree _ (by omega) _ (d.deg_power m)

theorem L_power (k : ℕ) (hk : k ≤ D+1) : d.L k = d.p.z ^ (D + 1 - k) := by
  induction hk using Nat.decreasingInduction with
  | self => rw [d.ambient, Nat.sub_self, pow_zero]
  | of_succ i hi ih =>
    rw [d.cut i (by omega), ih, ← pow_succ', show D + 1 - (i + 1) + 1 = D + 1 - i by omega]

theorem linearSpace (k : ℕ) (hk : 2*k ≤ D) :
    d.push (d.plane k) = d.p.z ^ (D + 1 - k) := by
  rw [d.compose k hk, d.L_power k (by omega)]

theorem push_coeff (r : R) (x : d.Q) :
    d.push (d.Q.coeff r * x) = d.p.P.coeff r * d.push x := by
  rw [← d.pullCoeff, d.projection]

theorem push_sum (a : Cell D → R) :
    d.push (combine d.Q (fun i : Cell D => d.plane i.val) a) =
      ∑ i, d.p.P.coeff (a i) * d.p.z ^ (D + 1 - i.val) := by
  rw [combine_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [d.push_coeff, d.linearSpace _ (by omega)]

/-- 線形部分空間の項に制限した押し出しの単射性。 -/
theorem inj : Set.InjOn d.push d.linear := by
  intro x hx y hy hxy
  obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.mp hx
  obtain ⟨b, rfl⟩ := AddMonoidHom.mem_range.mp hy
  rw [d.push_sum, d.push_sum] at hxy
  rw [d.p.independent hxy]

/-- 中央の次元を除き、同じ次元と押し出しをもつ平面の類は一致する。 -/
theorem plane_independence (k : ℕ) (hk : 2*k < D) (x : d.Q)
    (hx : x ∈ d.degree ((D : ℤ) - k)) (hp : d.push x = d.L k) : x = d.plane k := by
  apply d.inj (d.high_degree _ (by omega) _ hx) (d.plane_mem k (by omega))
  rw [hp, d.compose k (by omega)]

/-- §7.2 の幾何学的入力を既存の Quadric に接続する。 -/
def toQuadric : Quadric D where
  Q := d.Q
  P := d.p.P
  H := d.H
  z := d.p.z
  plane := d.plane
  push := d.push
  linear := d.linear
  plane_mem := d.plane_mem
  high := d.high
  stable := d.stable
  inj := d.inj
  projection x := by rw [← d.pullH, d.projection]
  scalar := d.push_coeff R.v
  divisor := by rw [d.quadricDivisor, show 2 = 1 + 1 from rfl, d.tensor, d.c₁_one]
  linearSpace := d.linearSpace
  top := d.p.top

theorem formula (k : ℕ) (h : 2*k < D) :
    d.H ^ (D-k) = d.plane k + d.plane k +
      (if 3 ≤ k then d.Q.v * d.plane (k-3) else 0) := by
  split
  · exact d.toQuadric.section_formula k (by omega) h
  · rw [add_zero]
    exact d.toQuadric.section_short k (by omega) h

/-- 15 変数、式 (10) の計算に使う D=14, k=3 の場合。 -/
theorem eleven (q : CellQuadric 14) :
    q.H ^ 11 = q.plane 3 + q.plane 3 + q.Q.v * q.plane 0 :=
  q.toQuadric.eleven

end CellQuadric
end
end H4

namespace H4.Ambient
noncomputable section

/-- D=14 の射影空間側の係数決定。幾何学的データを仮定せず、
R[Z]/(Z^16) で Z^11 [2]_F(Z) の全係数を求める。 -/
theorem eleven_coefficients (a : Fin 8 → R) :
    (∑ i, c 14 (a i) * z 14 ^ (15 - i.val)) =
        z 14 ^ 11 * law (c 14 R.v) (z 14) (z 14) ↔
      ∀ i, a i = (if i = 3 then 2 else 0) + (if i = 0 then R.v else 0) := by
  let b : Fin 8 → R := fun i =>
    (if i = 3 then 2 else 0) + (if i = 0 then R.v else 0)
  have hv : 4 * c 14 R.v = 0 := by
    simpa only [map_mul, map_ofNat, map_zero] using congrArg (c 14) R.four_v
  have hb : (∑ i, c 14 (b i) * z 14 ^ (15 - i.val)) =
      z 14 ^ 11 * law (c 14 R.v) (z 14) (z 14) := by
    rw [doubling _ hv]
    simp only [b, map_add, add_mul, Finset.sum_add_distrib, apply_ite (c 14),
      map_zero, map_ofNat, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    norm_num
    ring
  rw [← hb]
  constructor
  · intro h
    have he : a = b := (ProjectiveBundle.canonical 14).independent h
    exact congrFun he
  · intro h
    have he : a = b := funext h
    rw [he]

end
end H4.Ambient
end

/-! ## Orthogonal -/
section
/-!
# 直交グラスマン多様体と旗の体値点

Grassmannian は商の階数で添字付けされる。二次形式が消える部分空間を取り、
代数閉体上で任意の等方直線を延長する。
-/
noncomputable section
open Module QuadraticMap CategoryTheory AlgebraicGeometry
namespace H4.Orthogonal
variable {k : Type} [Field k] {n : ℕ}

abbrev Vec (k : Type) (n : ℕ) := Fin n → k
abbrev Form (k : Type) [Field k] (n : ℕ) := QuadraticForm k (Vec k n)

structure OGr (q : Form k n) (r : ℕ) where
  U : Submodule k (Vec k n)
  dim : finrank k U = r
  iso : ∀ x ∈ U, q x = 0

abbrev V (q : Form k 15) := OGr q 6
abbrev Small (q : Form k 9) := OGr q 3
abbrev QuadricPoints (q : Form k n) := {x : Projectivization k (Vec k n) //
    ∀ y ∈ x.submodule, q y = 0}

variable {q : Form k n} {r : ℕ}

def OGr.quotient (W : OGr q r) : Grassmannian k (Vec k n) (n-r) where
  toSubmodule := W.U
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by
    rw [rankAtStalk_eq_finrank_of_free]
    change finrank k (Vec k n ⧸ W.U) = n-r
    have h := W.U.finrank_quotient_add_finrank
    rw [W.dim, show finrank k (Vec k n) = n by simp [Vec]] at h
    omega

theorem OGr.quotient_injective : Function.Injective (OGr.quotient (q := q) (r := r)) := by
  rintro ⟨U,hU,u⟩ ⟨W,hW,w⟩ h
  have : U = W := congrArg Grassmannian.toSubmodule h
  cases this
  rfl

theorem OGr.range_quotient (hr : r ≤ n) (W : Grassmannian k (Vec k n) (n-r)) :
    W ∈ Set.range (OGr.quotient (q := q) (r := r)) ↔ ∀ y ∈ W.toSubmodule, q y = 0 := by
  constructor
  · rintro ⟨U,rfl⟩
    exact U.iso
  · intro h
    have he := W.rankAtStalk_eq (⊥ : PrimeSpectrum k)
    rw [rankAtStalk_eq_finrank_of_free] at he
    change finrank k (Vec k n ⧸ W.toSubmodule) = n-r at he
    have hd := W.toSubmodule.finrank_quotient_add_finrank
    rw [he, show finrank k (Vec k n) = n by simp [Vec]] at hd
    exact ⟨⟨W.toSubmodule, by omega, h⟩, Grassmannian.ext rfl⟩

def asLine (x : QuadricPoints q) : OGr q 1 :=
  ⟨x.val.submodule, x.val.finrank_submodule, x.property⟩

structure Incidence (q : Form k n) (r : ℕ) where
  x : QuadricPoints q
  W : OGr q r
  le : x.val.submodule ≤ W.U

private theorem outside (W U : Submodule k (Vec k n)) (h : finrank k U < finrank k W) :
    ∃ v ∈ W, v ∉ U :=
  Set.not_subset.mp (show ¬ (W : Set (Vec k n)) ⊆ U from
    fun le => (not_le.mpr h) (Submodule.finrank_mono le))

variable [IsAlgClosed k] [NeZero (2 : k)]

theorem new_vector (U : Submodule k (Vec k n)) (q : Form k n)
    (h : 2 * finrank k U + 2 ≤ n) :
    ∃ z ∈ LinearMap.BilinForm.orthogonal q.polarBilin U, z ∉ U ∧ q z = 0 := by
  let W := LinearMap.BilinForm.orthogonal q.polarBilin U
  have hW : finrank k U + 1 < finrank k W := by
    have e := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := q.polarBilin) U
    rw [show finrank k (Vec k n) = n by simp [Vec]] at e
    unfold W
    omega
  obtain ⟨x,hx,hu⟩ := outside W U (by omega)
  by_cases he : q x = 0
  · exact ⟨x,hx,hu,he⟩
  obtain ⟨y,hy,hy'⟩ := outside W (U ⊔ Submodule.span k {x})
    (by rw [Submodule.finrank_sup_span_singleton hu]; exact hW)
  obtain ⟨t,ht⟩ := exists_quadratic_eq_zero (b := polar q x y) (c := q y) he
    (IsAlgClosed.exists_eq_mul_self _)
  refine ⟨t • x + y, W.add_mem (W.smul_mem t hx) hy, ?_, ?_⟩
  · intro hh
    apply hy'
    exact Submodule.mem_sup.mpr ⟨_,hh,_,Submodule.mem_span_singleton.mpr ⟨-t,rfl⟩,
      by rw [neg_smul]; abel⟩
  · rw [QuadraticMap.map_add q, q.map_smul, q.polar_smul_left, smul_eq_mul, smul_eq_mul]
    linear_combination ht

theorem extend_one (U : OGr q r) (h : 2*r+2 ≤ n) :
    ∃ W : OGr q (r+1), U.U ≤ W.U := by
  obtain ⟨z,hz,hn,hq⟩ := new_vector U.U q (by rw [U.dim]; exact h)
  refine ⟨⟨U.U ⊔ Submodule.span k {z},
    by rw [Submodule.finrank_sup_span_singleton hn, U.dim], ?_⟩, le_sup_left⟩
  intro x hx
  obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hp : polar q y z = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hz y hy
  rw [QuadraticMap.map_add q, U.iso y hy, q.map_smul, hq, q.polar_smul_right, hp]
  simp

theorem extend (U : OGr q r) {s : ℕ} (hle : r ≤ s) (h : 2*s ≤ n) :
    ∃ W : OGr q s, U.U ≤ W.U := by
  induction s, hle using Nat.le_induction with
  | base => exact ⟨U,le_rfl⟩
  | succ i hi ih =>
    obtain ⟨W,hw⟩ := ih (by omega)
    obtain ⟨Z,hz⟩ := extend_one W (by omega)
    exact ⟨Z,hw.trans hz⟩

theorem incidence_surjective (q : Form k n) (h₁ : 1 ≤ r) (h₂ : 2*r ≤ n) :
    Function.Surjective (Incidence.x (q:=q) (r:=r)) := by
  intro x
  obtain ⟨W,hW⟩ := extend (asLine x) h₁ h₂
  exact ⟨⟨x,W,hW⟩,rfl⟩

structure Flag (s : Form k 16) where
  x : QuadricPoints s
  U₂ : OGr s 2
  U₃ : OGr s 3
  U₄ : OGr s 4
  le₂ : x.val.submodule ≤ U₂.U
  le₃ : U₂.U ≤ U₃.U
  le₄ : U₃.U ≤ U₄.U

def Flag.linear {s : Form k 16} (a : Flag s) : LinearFlag k :=
  ⟨s, a.x.val, a.U₄.U, a.U₄.dim, (a.le₂.trans a.le₃).trans a.le₄, a.U₄.iso⟩

theorem first_surjective (s : Form k 16) : Function.Surjective (Flag.x (s:=s)) := by
  intro x
  obtain ⟨U₂,h₂⟩ := extend_one (asLine x) (by decide)
  obtain ⟨U₃,h₃⟩ := extend_one U₂ (by decide)
  obtain ⟨U₄,h₄⟩ := extend_one U₃ (by decide)
  exact ⟨⟨x,U₂,U₃,U₄,h₂,h₃,h₄⟩,rfl⟩

end H4.Orthogonal
end
end

/-! ## FlagMap -/
section
/-!
# §8.2 最初の直線を取る射

スキームの体値点と等方旗の対応を入力とする。幾何学的な一般点における
旗の延長から支配性を示す。旗の関数体では点と射影 3 空間を同じ旗から作る。
-/
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace H4.Orthogonal
open Generic

variable {X Y S : Scheme.{0}} {k : Type} [Field k]

abbrev Points (p : X ⟶ S) (b : Spec (.of k) ⟶ S) := {x : Spec (.of k) ⟶ X // x ≫ p = b}

structure Represents (f : Y ⟶ X) (p : X ⟶ S) (b : Spec (.of k) ⟶ S) where
  s : Form k 16
  quadric : QuadricPoints s ≃ Points p b
  flags : Flag s ≃ Points (f ≫ p) b
  first : ∀ a, (flags a).val ≫ f = (quadric a.x).val

structure Geometric (f : Y ⟶ X) [IsIntegral X] (p : X ⟶ S) where
  K : Type
  [field : Field K]
  [closed : IsAlgClosed K]
  [two : NeZero (2 : K)]
  extensionMap : Spec (.of K) ⟶ Spec X.functionField
  rep : Represents (k:=K) f p (extensionMap ≫ eta X ≫ p)

attribute [instance] Geometric.field Geometric.closed Geometric.two

variable {f : Y ⟶ X} {p : X ⟶ S}

theorem Geometric.dominant [IsIntegral X] (d : Geometric f p) : IsDominant f := by
  let x : Points (k:=d.K) p (d.extensionMap ≫ eta X ≫ p) := ⟨d.extensionMap ≫ eta X, Category.assoc ..⟩
  obtain ⟨a,ha⟩ := first_surjective d.rep.s (d.rep.quadric.symm x)
  have h : (d.rep.flags a).val ≫ f = d.extensionMap ≫ eta X := by
    rw [d.rep.first, ha, Equiv.apply_symm_apply]
  have hr : genericPoint X ∈ Set.range f := by
    let t : Spec (.of d.K) := IsLocalRing.closedPoint _
    refine ⟨(d.rep.flags a).val t, ?_⟩
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    have hm : eta X (d.extensionMap t) ∈ Set.range (X.fromSpecStalk (genericPoint X)) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hm
    exact (Specializes.antisymm hm ((genericPoint_spec X).specializes trivial)).eq
  refine ⟨fun z => ?_⟩
  exact closure_mono (Set.singleton_subset_iff.mpr hr)
    ((genericPoint_spec X).specializes (Set.mem_univ z)).mem_closure

variable [IsIntegral Y]

abbrev GenericFlag (f : Y ⟶ X) (p : X ⟶ S) :=
  Represents (k:=Y.functionField) f p (eta Y ≫ f ≫ p)

namespace GenericFlag
variable (g : GenericFlag f p)

def flag : Flag g.s := g.flags.symm ⟨eta Y, rfl⟩

def planePoint (a : Projective3 Y.functionField) : Spec Y.functionField ⟶ X :=
  (g.quadric ⟨g.flag.linear.plane a,g.flag.linear.on_quadric a⟩).val

theorem firstLine (a : Projective3 Y.functionField) (ha : g.flag.linear.plane a = g.flag.x.val) :
    g.planePoint a = eta Y ≫ f := by
  have hx : (⟨g.flag.linear.plane a,g.flag.linear.on_quadric a⟩ : QuadricPoints g.s) =
      g.flag.x := Subtype.ext ha
  rw [planePoint, hx, ← g.first, flag, Equiv.apply_symm_apply]

end GenericFlag
end H4.Orthogonal
end
end

/-! ## GeometricProjection -/
section
/-! # 命題9、段階 C。体値点・閉包・係数変更・線形切断を接続する。 -/

open TensorProduct CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace H4.Geometry
open Generic Generic.Cycles

structure Diagram (T L K : Theory) where
  S : Scheme.{0}
  X : Scheme.{0}
  Y : Scheme.{0}
  V : Scheme.{0}
  [intX : IsIntegral X]
  [intY : IsIntegral Y]
  f : Y ⟶ X
  base : X ⟶ S
  v₀ : V ⟶ S
  geometric : Orthogonal.Geometric f base
  points : Orthogonal.GenericFlag f base
  genericPull : (pullback (eta X ≫ base) v₀ ⟶ pullback base v₀) → (T →+ L)
  changePull : (pullback (point f ≫ base) v₀ ⟶ pullback (eta X ≫ base) v₀) → (L →+ K)
  pointPull : (pullback (point f ≫ base) v₀ ⟶ pullback base v₀) → (T →+ K)
  functorial : ∀ a b x, pointPull (a ≫ b) x = changePull a (genericPull b x)

attribute [instance] Diagram.intX Diagram.intY

def Diagram.tri {T L K : Theory} (d : Diagram T L K) : Triangle T L K where
  S := d.S
  X := d.X
  Y := d.Y
  V := d.V
  f := d.f
  dom := d.geometric.dominant
  base := d.base
  v₀ := d.v₀
  flag := d.points.flag.linear
  planePoint := d.points.planePoint
  firstLine := d.points.firstLine
  genericPull := d.genericPull
  changePull := d.changePull
  pointPull := d.pointPull
  functorial := d.functorial

variable {s : Split} {F L K : Stage s}

/-- The two additive comparisons are the input from Levine–Morel.
    There is no hypothesis on the surjectivity of restriction. -/
structure Compare (M : Lazard.base.Graded L) {T : Theory} (d : Diagram T L.A K.A)
    (ds : AddSubgroup T) where
  product : Lazard.base.Model T
  pull : product.Pull M.toModel d.tri.generic
  eqS : (product.O ⊗[Lazard.base.Λ] ℤ) ≃+ CH (total d.base d.v₀) 0
  eqT : (M.O ⊗[Lazard.base.Λ] ℤ) ≃+ CH (fiber d.base d.v₀) 0
  natural : ∀ x, eqT (Algebra.TensorProduct.map pull.f (AlgHom.id Lazard.base.Λ ℤ) x) =
    resCH d.base d.v₀ 0 (eqS x)
  π₅ : T →+ T
  degree : ∀ x, π₅ x ∈ ds
  homogeneous : ∀ x, d.tri.generic (π₅ x) = M.π 5 (d.tri.generic x)

def Compare.spec {M : Lazard.base.Graded L} {T : Theory} {d : Diagram T L.A K.A}
    {ds : AddSubgroup T} (c : Compare M (K:=K) d ds) :
    Specialization T L.A d.tri.generic ds (L.degree 5) :=
  c.pull.specialization
    (surjective_of_compare d.base d.v₀ _ (Lazard.compare8 c.eqS) (Lazard.compare8 c.eqT)
      (Lazard.compare8_natural d.base d.v₀ c.pull.f c.eqS c.eqT c.natural))
    c.π₅ (M.π 5) c.degree (M.fixed 5) c.homogeneous

/-- The quadric is supplied via cell localization and divisor data. -/
structure Product (F L K : Stage s) (M : Lazard.base.Graded L) where
  X : CellQuadric 14
  T : Theory
  deg : ℕ → AddSubgroup T
  H : T
  mulH : ∀ i t, t ∈ deg i → H * t ∈ deg (i+1)
  pr : T →+ F.A
  prDeg : ∀ i t, t ∈ deg (i+14) → pr t ∈ F.degree i
  d : Diagram T L.A K.A
  compare : Compare M (K:=K) d (deg 5)
  extension : ∀ y, K.res (d.tri.toFlag y) = L.res y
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
  coeff : ∀ y, push (pullX X.Q.v * y) = s.A.v * push y
  P₃ : Inclusion T B s.A bc push (pullX (X.plane 3)) (fun a => K.res (prP (onPlane a)))
  x : ∀ a, d.tri.planePoint a = point d.f →
    Inclusion T B s.A bc push (pullX (X.plane 0)) (fun t => K.res (d.tri.atPoint t))

variable {M : Lazard.base.Graded L}

def Product.projection (p : Product F L K M) : H4.Projection F L K where
  X := p.X.toQuadric
  T := p.T
  deg := p.deg
  H := p.H
  mulH := p.mulH
  pr := p.pr
  prDeg := p.prDeg
  tri := p.d.tri
  spec := p.compare.spec
  extension := p.extension
  PT := p.PT
  pDeg := p.pDeg
  onPlane := p.onPlane
  pullDeg := p.pullDeg
  prP := p.prP
  planeDeg := p.planeDeg
  B := p.B
  bc := p.bc
  pullX := p.pullX
  bcH := p.bcH
  push := p.push
  baseChange := p.baseChange
  coeff := p.coeff
  P₃ := p.P₃
  x := p.x

theorem Product.eq10 (p : Product F L K M) (γ : L.A) (hγ : γ ∈ L.degree 5) :
    ∃ z ∈ F.degree 2, ∃ u ∈ K.degree 2, F.res z = K.res u + K.res u + s.A.v * L.res γ :=
  p.projection.eq10 γ hγ

end H4.Geometry
end
end

/-! ## SplitSq -/
section
/-!
# 分裂型 OGr(3,9) 上の特殊類に対する Steenrod 演算

V = OGr(3,9), Y = Fl(1,3;9), Q = OGr(1,9) とし、p : Y → Q, r : Y → V。
多項式の X は演算が増やす余次元を表す。添字 j で Q 上の (5-j) 次元の
線形空間を指す。V 上ではその引き戻しを押し出して eⱼ とする。

* A. Vishik, Fields of u-invariant 2ʳ+1, Prop. 2.9
* N. A. Karpenko, Some additional material, (1.1)
* EKM, The algebraic and geometric theory of quadratic forms, §§61, 86

一般の Chow 群での自然性、閉埋め込みと固有射に対する公式、
Euler 完全列による Chern 類、分裂後の旗への引き戻しは入力とする。
-/
namespace H4.SplitSq
open Polynomial
noncomputable section

section Polynomial
variable {R : Type} [CommRing R]

/-- 線束の Chern 多項式。 -/
def line (x : R) : R[X] := 1 + C x * X

theorem line_coeff (x : R) (n k : ℕ) :
    ((line x)^n).coeff k = (n.choose k : R) * x^k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ', line, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul]
    cases k with
    | zero => simp [line] at ih ⊢; simpa using ih 0
    | succ k =>
      rw [coeff_X_mul]
      unfold line at ih
      rw [ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

theorem cancel_euler [CharP R 2] (D t I : R) (ht : t^4 = 0)
    (euler : I * (D^3 + t * D^2 + t^2 * D + t^3) = 1) :
    I * D^4 = D + t := by
  let A := D^3 + t * D^2 + t^2 * D + t^3
  have h : A * (D+t) = D^4 := by
    rw [← CharTwo.sub_eq_add, ← sub_zero (D^4), ← ht]
    unfold A
    ring
  rw [← h, ← mul_assoc, show I * A = 1 from euler, one_mul]

end Polynomial

/-- 線形空間 i : ℙ^(5-j) ↪ Q⁷ の法束。
    射影空間 ℙ⁸ の中では余次元 j+3、二次超曲面の法束は 𝒪(2)。 -/
structure LinearSection {Q : Type} [CommRing Q] (H z : Q) (j : ℕ)
    (total : Q →+ Q[X]) where
  B : Type
  [ringB : CommRing B]
  [charB : CharP B 2]
  restrict : Q →+* B
  gysin : B[X] →+ Q[X]
  fundamental : gysin 1 = C z
  project : ∀ (F : Q[X]) b, gysin (F.map restrict * b) = F * gysin b
  normal : B[X]
  exactSequence : normal * line (2 * restrict H) = line (restrict H) ^ (j+3)
  wu : total z = gysin normal

attribute [instance] LinearSection.ringB LinearSection.charB

theorem LinearSection.compute {Q : Type} [CommRing Q] {H z : Q} {j : ℕ}
    {T : Q →+ Q[X]} (i : LinearSection H z j T) :
    T z = line H ^ (j+3) * C z := by
  have h2 : (2 : i.B) = 0 := by simpa using CharP.cast_eq_zero i.B 2
  have h := i.exactSequence
  rw [h2, zero_mul, show line (0 : i.B) = 1 by simp [line], mul_one] at h
  have hp := i.project (line H ^ (j+3)) 1
  simp only [mul_one, i.fundamental, line, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] at hp
  rw [i.wu, h]
  exact hp

/-- V 上の商束の第一 Chern 類を c とする。自明束に含まれる階数 3 の
    部分束の Chern 類 uᵢ は (1+c)(1+u₁+u₂+u₃)=1 を満たす。
    Q 上で plane j は ℓ₅₋ⱼ。Y から V への射は相対次元 2 の射影束。 -/
structure Incidence where
  V : Type
  Y : Type
  Q : Type
  [vRing : CommRing V]
  [yRing : CommRing Y]
  [qRing : CommRing Q]
  [vChar : CharP V 2]
  [yChar : CharP Y 2]
  [qChar : CharP Q 2]
  c : V
  u : ℕ → V
  whitney : u 1 + c = 0 ∧ u 2 + c*u 1 = 0 ∧ u 3 + c*u 2 = 0 ∧ c*u 3 = 0
  H : Q
  plane : ℕ → Q
  empty : ∀ j, 5 < j → plane j = 0
  cut : ∀ j, 2 ≤ j → H * plane j = plane (j+1)
  p : Q →+* Y
  r : V →+* Y
  push : Y →+ V
  projection : ∀ a y, push (r a * y) = a * push y
  totalQ : Q →+ Q[X]
  totalY : Y →+ Y[X]
  sq : ℕ → V →+ V
  linear : ∀ j, 2 ≤ j → j ≤ 5 → LinearSection H (plane j) j totalQ
  natural : ∀ z, totalY (p z) = (totalQ z).map p
  invT : Y[X]
  /-- Euler 完全列。Tᵣ + 1 = r*U ⊗ 𝒪(1) に対する Chern 多項式。 -/
  euler : invT * (line (p H)^3 + (C (r (u 1))*X) * line (p H)^2 +
    (C (r (u 2))*X^2) * line (p H) + C (r (u 3))*X^3) = 1
  /-- 固有射に対する Steenrod 演算の公式。 -/
  proper : ∀ k y, sq k (push y) = push ((invT * totalY y).coeff k)

attribute [instance] Incidence.vRing Incidence.yRing Incidence.qRing
  Incidence.vChar Incidence.yChar Incidence.qChar

namespace Incidence
variable (I : Incidence)

def e (j : ℕ) : I.V := I.push (I.p (I.plane j))

theorem above (j : ℕ) (hj : 5 < j) : I.e j = 0 := by
  rw [e, I.empty _ hj, map_zero, map_zero]

theorem classes : I.u 1 = I.c ∧ I.u 2 = I.c^2 ∧ I.u 3 = I.c^3 ∧ I.c^4 = 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := I.whitney
  rw [← CharTwo.sub_eq_add, sub_eq_zero] at h1 h2 h3
  rw [h1, ← pow_two] at h2
  rw [h2, ← pow_succ'] at h3
  rw [h3, ← pow_succ'] at h4
  exact ⟨h1,h2,h3,h4⟩

theorem relative : I.invT * line (I.p I.H)^4 = line (I.p I.H) + C (I.r I.c)*X := by
  obtain ⟨h1,h2,h3,h4⟩ := I.classes
  apply cancel_euler
  · rw [mul_pow, ← map_pow, ← map_pow, h4, map_zero, map_zero, zero_mul]
  · have h := I.euler
    rw [h1,h2,h3, map_pow, map_pow, map_pow, map_pow] at h
    rw [mul_pow, mul_pow]
    exact h

theorem cut_pow (j : ℕ) (lo : 2 ≤ j) (k : ℕ) :
    I.H^k * I.plane j = I.plane (j+k) := by
  induction k with
  | zero => rw [pow_zero, one_mul, Nat.add_zero]
  | succ k ih => rw [pow_succ', mul_assoc, ih, I.cut _ (by omega), Nat.add_assoc]

/-- 余次元 k の成分を取り出す前に相対接束の補正を行う。 -/
theorem corrected (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 5) :
    I.invT * I.totalY (I.p (I.plane j)) =
      (line (I.p I.H)^j + X * (C (I.r I.c) * line (I.p I.H)^(j-1))) *
        C (I.p (I.plane j)) := by
  rw [I.natural, (I.linear j lo hi).compute, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C]
  have hp : (line I.H).map I.p = line (I.p I.H) := by simp [line]
  rw [hp, ← mul_assoc, show j+3 = 4+(j-1) by omega, pow_add, ← mul_assoc,
    I.relative]
  congr 1
  rw [add_mul, ← pow_succ', show j-1+1 = j by omega]
  ring

theorem push_term (j : ℕ) (lo : 2 ≤ j) (m k : ℕ) :
    I.push (((m.choose k : I.Y) * (I.p I.H)^k) * I.p (I.plane j)) =
      (m.choose k : I.V) * I.e (j+k) := by
  rw [mul_assoc, ← map_pow, ← map_mul, I.cut_pow _ lo]
  simpa only [nsmul_eq_mul, e] using map_nsmul I.push (m.choose k) (I.p (I.plane (j+k)))

/-- Vishik, Prop. 2.9 の OGr(3,9) への特殊化。次数 k+1 は任意。 -/
theorem special_sq (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 5) (k : ℕ) :
    I.sq (k+1) (I.e j) =
    (j.choose (k+1) : I.V) * I.e (j+(k+1)) +
      I.c * (((j-1).choose k : I.V) * I.e (j+k)) := by
  rw [e, I.proper, I.corrected j lo hi, coeff_mul_C, coeff_add,
    coeff_X_mul, coeff_C_mul, line_coeff, line_coeff, add_mul, map_add,
    mul_assoc (I.r I.c), I.projection, I.push_term j lo, I.push_term j lo]

/-- ℓ₀ の像である e₅。正次数のうち Sq¹ だけが残る。 -/
theorem sq_one_e5 : I.sq 1 (I.e 5) = I.c * I.e 5 := by
  rw [I.special_sq 5 (by decide) (by decide) 0, I.above _ (by decide)]
  simp

theorem sq_high_e5 (k : ℕ) : I.sq (k+2) (I.e 5) = 0 := by
  rw [I.special_sq 5 (by decide) (by decide) (k+1), I.above _ (by omega), I.above _ (by omega)]
  simp

end Incidence

/-! ## 旗 Fl(3,4;9) への引き戻しによる非消滅の判定
W = OGr(4,9) の分裂後の法 2 の関係は x₁²=x₂, x₂²=x₄, x₃²=x₄²=0。
そこで x=x₁, y=x₃ とおき、さらに ξ を加えた旗の表示
𝔽₂[x,y,ξ]/(x⁸,y²,ξ⁴) を逐次商環として構成する。
-/
namespace FlagRing

variable {R : Type} [CommRing R]
def ideal (R : Type) [CommRing R] (n : ℕ) : Ideal R[X] := Ideal.span {X^n}
abbrev Trunc (R : Type) [CommRing R] (n : ℕ) := R[X] ⧸ ideal R n
def proj (n : ℕ) : R[X] →+* Trunc R n := Ideal.Quotient.mk _
def gen (R : Type) [CommRing R] (n : ℕ) : Trunc R n := proj n X
def incl (n : ℕ) : R →+* Trunc R n := (proj n).comp C

theorem vanish (n : ℕ) : gen R n ^ n = 0 := by
  rw [gen, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- n 未満の冪にかかる係数は商を取っても失われない。 -/
theorem term_ne {n k : ℕ} (hk : k < n) {a : R} (ha : a ≠ 0) :
    incl n a * gen R n ^ k ≠ 0 := by
  intro h
  change proj n (C a) * proj n X ^ k = 0 at h
  rw [← map_pow, ← map_mul] at h
  have hd : X ^ n ∣ C a * X ^ k :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h0 := X_pow_dvd_iff.mp hd k hk
  rw [coeff_C_mul_X_pow, if_pos rfl] at h0
  exact ha h0

theorem incl_ne {n : ℕ} (hn : 0 < n) {a : R} (ha : a ≠ 0) :
    incl n a ≠ 0 := by simpa using term_ne hn ha

theorem power_ne [Nontrivial R] {n k : ℕ} (hk : k < n) : gen R n ^ k ≠ 0 := by
  simpa using term_ne hk (one_ne_zero : (1:R) ≠ 0)

abbrev Base := Trunc (ZMod 2) 8
abbrev W := Trunc Base 2
abbrev Z := Trunc W 4

def x : Base := gen (ZMod 2) 8
def y : W := gen Base 2
def ξ : Z := gen W 4
def xW (i : ℕ) : W :=
  if i = 3 then y else if i ≤ 4 then incl 2 (x^i) else 0

theorem xW_sq : (xW 1)^2 = xW 2 ∧ (xW 2)^2 = xW 4 ∧
    (xW 3)^2 = 0 ∧ (xW 4)^2 = 0 := by
  simp only [xW, show (1:ℕ) ≠ 3 by decide, show (2:ℕ) ≠ 3 by decide,
    show (4:ℕ) ≠ 3 by decide, if_pos, Nat.reduceLeDiff, pow_one]
  simp [← map_pow, ← pow_mul, x, y, vanish]

theorem point_ne : xW 1 * xW 2 * xW 3 * xW 4 ≠ 0 := by
  have h := term_ne (R := Base) (n := 2) (k := 1) (by decide)
    (power_ne (R := ZMod 2) (n := 8) (k := 7) (by decide))
  change incl 2 (x ^ 7) * y ^ 1 ≠ 0 at h
  rw [pow_one] at h
  simp only [xW]
  simp
  rw [mul_right_comm _ y, ← pow_succ', ← pow_add, ← map_pow]
  exact h

theorem detect : ξ * (ξ * incl 4 (xW 4)) ≠ 0 := by
  have h₄ : xW 4 ≠ 0 := by
    simpa [xW, x] using incl_ne (n := 2) (by decide)
      (power_ne (R := ZMod 2) (n := 8) (k := 4) (by decide))
  rw [← mul_assoc, ← pow_two, mul_comm]
  exact term_ne (by decide) h₄

theorem two_zero : (2 : Z) = 0 := by
  let f : ZMod 2 →+* Z := (incl 4).comp ((incl 2).comp (incl 8))
  simpa only [map_ofNat, map_zero] using congrArg f (by decide : (2 : ZMod 2) = 0)

end FlagRing

open FlagRing

/-- 式 (3) を得るために使う整係数での入力。
    F は分裂した旗の整係数 Chow 環。wᵢ は W 上の商束の Chern 類を
    旗に引き戻したもの。f は V からの引き戻し。π は旗の表示への写像。
    旗の表示への同型も、f の単射性も必要としない。 -/
structure Comparison {S : Type} [CommRing S] (c e : S) where
  F : Type
  [ringF : CommRing F]
  f : S →+* F
  π : F →+* Z
  xi : F
  w : ℕ → F
  x : ℕ → F
  identifyXi : π xi = ξ
  identifyX : ∀ j, 1 ≤ j → j ≤ 4 → π (x j) = incl 4 (xW j)
  double : ∀ j, 1 ≤ j → j ≤ 4 → w j = 2*x j
  top : w 5 = 0
  /-- 全 Chern 類 f*c(E/U₃)=(1+ξ)c(E/U₄) の第 1, 5 成分。
      後者には c₅=2e₅ を代入する。 -/
  pullOne : f c = w 1 + xi
  pullFive : f (2*e) = w 5 + xi * w 4
  torsionFree : ∀ a b : F, 2*a = 2*b → a = b

attribute [instance] Comparison.ringF

namespace Comparison
variable {S : Type} [CommRing S] {c e : S} (D : Comparison c e)

theorem pull_c : D.π (D.f c) = ξ := by
  rw [D.pullOne, D.double 1 (by decide) (by decide), map_add, map_mul, map_ofNat,
    two_zero, zero_mul, zero_add, D.identifyXi]

theorem pull_e : D.π (D.f e) = ξ * incl 4 (xW 4) := by
  have h := D.pullFive
  rw [map_mul, map_ofNat, D.top, zero_add, D.double 4 (by decide) (by decide),
    mul_left_comm] at h
  rw [D.torsionFree _ _ h, map_mul, D.identifyXi, D.identifyX 4 (by decide) (by decide)]

include D in
theorem basis : ¬ ∃ z : S, c * e = 2*z := by
  rintro ⟨z,h⟩
  have hm := congrArg D.π (congrArg D.f h)
  rw [map_mul D.f, map_mul D.π, D.pull_c, D.pull_e, map_mul D.f, map_mul D.π,
    map_ofNat, map_ofNat, two_zero, zero_mul] at hm
  exact detect hm

end Comparison

namespace Incidence
variable (I : Incidence)

/-- 補題 4 の指数が最大のときに許される単項式のうち、余次元 6 のもの。
    係数が 1 の単項式だけを台に記録する。 -/
def permitted (y : I.V) : Prop :=
  ∃ T : Finset Steenrod.Index,
    (∀ p ∈ T, p.1 + ∑ j ∈ p.2, j = 6) ∧
    (∀ p ∈ T, ∀ j ∈ p.2, 4+2 ≤ j) ∧
    y = ∑ p ∈ T, I.c ^ p.1 * ∏ j ∈ p.2, I.e j

theorem permitted_zero {y : I.V} (h : I.permitted y) : y = 0 := by
  obtain ⟨T,deg,ok,rfl⟩ := h
  apply Finset.sum_eq_zero
  intro p hp
  rcases Finset.eq_empty_or_nonempty p.2 with hj | ⟨j,hj⟩
  · have hd := deg p hp
    rw [hj, Finset.sum_empty, Nat.add_zero] at hd
    rw [hd, show 6 = 4+2 by rfl, pow_add, I.classes.2.2.2, zero_mul, zero_mul]
  · rw [Finset.prod_eq_zero hj (I.above _ (ok p hp j hj)), mul_zero]

end Incidence

/-- 整係数から法 2 への還元と演算のリフトに関する両立条件。
    ここでは Sq¹(e₅) の具体値も c₁e₅ の非消滅も仮定しない。 -/
structure Realization {S : Type} [CommRing S] (c e : S) (sq : ℕ → S → S) where
  I : Incidence
  red : S →+* I.V
  ker : ∀ z : S, red z = 0 → ∃ y, z = 2*y
  cClass : red c = I.c
  eClass : red e = I.e 5
  compatibility : ∀ k a, red (sq k a) = I.sq k (red a)
  flags : Comparison c e

namespace Realization
variable {S : Type} [CommRing S] {c e : S} {sq : ℕ → S → S} (D : Realization c e sq)

theorem nonzero : D.I.sq 1 (D.I.e 5) ≠ 0 := by
  rw [D.I.sq_one_e5, ← D.cClass, ← D.eClass, ← map_mul]
  intro h
  exact D.flags.basis (D.ker _ h)

include D in
theorem wu : ∃ z : S, sq 1 e = ((9-3-1 : ℕ)*c - (7-2-1 : ℕ)*c) * e + 2*z := by
  have h : D.red (sq 1 e - c*e) = 0 := by
    rw [map_sub, D.compatibility, D.eClass, D.I.sq_one_e5, map_mul, D.cClass, D.eClass,
      sub_self]
  obtain ⟨z,hz⟩ := D.ker _ h
  refine ⟨z, ?_⟩
  have hnum : ((9-3-1 : ℕ)*c - (7-2-1 : ℕ)*c) = c := by
    simp
    ring
  rw [hnum, ← hz, add_sub_cancel]

include D in
theorem nilpotent : ∃ z : S, c^4 = 2*z := by
  apply D.ker
  rw [map_pow, D.cClass, D.I.classes.2.2.2]

end Realization

open Steenrod

/-- §4 の最後の段。幾何学的入力のうち演算と基底に関する四条件を
    旗の比較、接束の公式、補題 4 の添字条件から組み立てる。 -/
structure Data where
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
  geom : Realization c e sq
  lemma4 : ∀ b : U, geom.I.permitted (geom.red (res b))

attribute [instance] Data.groupU Data.ringS

namespace Data
variable (D : Data)

/-- 余次元 6 の有理像は法 2 で零。 -/
theorem imageZero (b : D.U) : ∃ z : D.S, D.res b = 2*z :=
  D.geom.ker _ (D.geom.I.permitted_zero (D.lemma4 b))

def toLastStep : LastStep where
  U := D.U
  S := D.S
  P := D.P
  G := D.G
  generic := D.generic
  onto := D.onto
  lift := D.lift
  e := D.e
  c := D.c
  res := D.res
  sq := D.sq
  a := D.a
  constantTerm := D.constantTerm
  b := D.b
  beta := D.beta
  cliffordPartner := D.cliffordPartner
  support := D.support
  formulas := D.formulas
  wu := D.geom.wu
  onlyPower := by
    intro b
    obtain ⟨z,hz⟩ := D.imageZero b
    exact ⟨0,z,by simpa using hz⟩
  nilpotent := D.geom.nilpotent
  basis := D.geom.flags.basis

theorem exclude (h : D.cliffordPartner) : ¬ ∃ x : D.G, D.lift x = D.e :=
  D.toLastStep.exclude h

end Data

/-!
## 旗の表示での演算の構成
以下は抽象的な交叉理論の仮定には依存しない。
分裂型 OGr(4,9) の生成元 x₁ と x₃ にはそれぞれ x₁+x₂X と x₃+x₄X を、
直線束の ξ には ξ+ξ²X を対応させる。商環上で定義できることを確認し、
引き戻された OGr(3,9) の生成元が張る部分環上に演算を制限する。
-/
namespace FlagRing

variable {R A : Type} [CommRing R] [CommRing A]

def extend (n : ℕ) (f : R →+* A) (a : A) (h : a^n = 0) : Trunc R n →+* A :=
  Ideal.Quotient.lift (ideal R n) (eval₂RingHom f a) (by
    intro p hp
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp hp
    rw [hq, map_mul, map_pow, show eval₂RingHom f a X = a by simp, h, zero_mul])

@[simp] theorem extend_gen (n : ℕ) (f : R →+* A) (a : A) (h : a^n = 0) :
    extend n f a h (gen R n) = a := by
  change eval₂RingHom f a X = a
  simp

@[simp] theorem extend_incl (n : ℕ) (f : R →+* A) (a : A) (h : a^n = 0) (b : R) :
    extend n f a h (incl n b) = f b := by
  change eval₂RingHom f a (C b) = f b
  simp

def u : Z := incl 4 (incl 2 x)
def v : Z := incl 4 y

theorem u8 : u^8 = 0 := by
  rw [u, ← map_pow, ← map_pow, x, vanish, map_zero, map_zero]

theorem v2 : v^2 = 0 := by
  rw [v, ← map_pow, y, vanish, map_zero]

theorem ξ4 : ξ^4 = 0 := vanish _

theorem poly_two : (2 : Z[X]) = 0 := by
  simpa only [map_ofNat,map_zero] using congrArg (C : Z →+* Z[X]) two_zero

theorem poly_square (a b : Z[X]) : (a+b)^2 = a^2+b^2 := by
  linear_combination a * b * poly_two

def twist (a : Z) : Z[X] := C a + C (a^2) * X

theorem twist_nil (a : Z) (n : ℕ) (h : a^n = 0) : twist a ^ n = 0 := by
  have he : twist a = C a * (1 + C a * X) := by
    rw [twist, map_pow]
    ring
  rw [he]
  have hp := mul_pow (C a) (1 + C a * X) n
  apply hp.trans
  rw [← map_pow, h, map_zero, zero_mul]

def onBase : Base →+* Z[X] :=
  extend 8 (C.comp ((incl 4).comp ((incl 2).comp (incl 8)))) (twist u) (twist_nil _ _ u8)

def onW : W →+* Z[X] :=
  extend 2 onBase (C v + C (u^4) * X) (by
    rw [poly_square, mul_pow (C (u^4)) X 2, ← map_pow, ← map_pow, ← pow_mul, v2,
      show 4*2 = 8 by rfl, u8, map_zero, zero_mul, add_zero])

/-- 総演算。環準同型であるため Cartan の公式は全要素で成り立つ。 -/
def total : Z →+* Z[X] := extend 4 onW (twist ξ) (twist_nil _ _ ξ4)

theorem total_u : total u = twist u := by
  change total (incl 4 (incl 2 (gen (ZMod 2) 8))) = twist u
  rw [total, extend_incl, onW, extend_incl, onBase, extend_gen]

theorem total_v : total v = C v + C (u^4) * X := by
  rw [v, total, extend_incl, onW, y, extend_gen]
  rfl

theorem total_ξ : total ξ = twist ξ := by
  change total (gen W 4) = twist ξ
  rw [total, extend_gen]

theorem total_u2 : total (u^2) = C (u^2) + C (u^4) * X^2 := by
  rw [map_pow, total_u, twist, poly_square, mul_pow (C (u^2)) X 2, ← map_pow, ← map_pow, ← pow_mul]

theorem total_u4 : total (u^4) = C (u^4) := by
  rw [show u^4 = (u^2)^2 by ring, map_pow total, total_u2, poly_square, mul_pow (C (u^4)) (X^2) 2,
    ← map_pow, ← map_pow, ← pow_mul u 4 2, show 4*2 = 8 by rfl, u8,
    map_zero, zero_mul, add_zero]

def E₂ : Z := u^2 + ξ*u
def E₃ : Z := v + ξ*u^2
def E₄ : Z := u^4 + ξ*v
def E₅ : Z := ξ*u^4

theorem E₅_flag : E₅ = ξ * incl 4 (xW 4) := by
  simp [E₅, u, xW]

theorem ξE₅_ne : ξ*E₅ ≠ 0 := by rw [E₅_flag]; exact detect

theorem total_E₅ : total E₅ = C E₅ + C (ξ*E₅) * X := by
  rw [E₅, map_mul total, total_ξ, total_u4, twist]
  simp only [map_mul,map_pow]
  ring

theorem total_E₄ :
    total E₄ = C E₄ + C (ξ*E₄) * X + C (ξ*E₅) * X^2 := by
  rw [E₄, map_add total, map_mul total, total_u4, total_ξ, total_v, E₅, twist]
  simp only [map_add, map_mul, map_pow]
  ring

theorem cancel_pair (a b z : Z) : a + z + z + b = a + b := by
  rw [add_assoc a, ← two_mul, two_zero, zero_mul, add_zero]

theorem middle_eq : E₄ + ξ*E₃ = u^4 + ξ^2*u^2 := by
  rw [E₄, E₃, mul_add, ← add_assoc, ← mul_assoc ξ ξ, ← pow_two, cancel_pair]

theorem total_E₃ :
    total E₃ = C E₃ + C (E₄ + ξ*E₃) * X + C E₅ * X^2 + C (ξ*E₅) * X^3 := by
  rw [middle_eq, E₃, map_add total, map_mul total, total_u2, total_ξ, total_v, E₅, twist]
  simp only [map_add, map_mul, map_pow]
  ring

theorem total_E₂ :
    total E₂ = C E₂ + C (ξ*E₂) * X + C (E₄ + ξ*E₃) * X^2 := by
  rw [middle_eq, E₂, map_add total, map_mul total, total_u2, total_ξ, total_u, twist, twist]
  simp only [map_add, map_mul, map_pow]
  ring


/-- 式 (3) の像となる五つの元で生成される部分環。 -/
def generators : Set Z := {ξ, E₂, E₃, E₄, E₅}
def V : Subring Z := Subring.closure generators

theorem mc : ξ ∈ V := Subring.subset_closure (by simp [generators])
theorem m2 : E₂ ∈ V := Subring.subset_closure (by simp [generators])
theorem m3 : E₃ ∈ V := Subring.subset_closure (by simp [generators])
theorem m4 : E₄ ∈ V := Subring.subset_closure (by simp [generators])
theorem m5 : E₅ ∈ V := Subring.subset_closure (by simp [generators])

def stable (p : Z[X]) : Prop := ∀ k : ℕ, p.coeff k ∈ V

theorem const_mem {a : Z} (h : a ∈ V) : stable (C a) := by
  intro k
  rw [coeff_C]
  split
  · exact h
  · exact V.zero_mem

theorem mono_mem {a : Z} (h : a ∈ V) (r : ℕ) : stable (C a * X ^ r) := by
  intro k
  rw [coeff_C_mul_X_pow]
  split
  · exact h
  · exact V.zero_mem

theorem first_mem {a : Z} (h : a ∈ V) : stable (C a * X) := by
  simpa only [pow_one] using mono_mem h 1

theorem stable_add {p q : Z[X]} (hp : stable p) (hq : stable q) : stable (p+q) := by
  intro k
  rw [coeff_add]
  exact V.add_mem (hp k) (hq k)

theorem stable_gen (a : Z) (ha : a ∈ generators) : stable (total a) := by
  have mid := V.add_mem m4 (V.mul_mem mc m3)
  have top := V.mul_mem mc m5
  simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · rw [total_ξ, twist]
    exact stable_add (const_mem mc) (first_mem (V.pow_mem mc 2))
  · rw [total_E₂]
    exact stable_add (stable_add (const_mem m2) (first_mem (V.mul_mem mc m2))) (mono_mem mid 2)
  · rw [total_E₃]
    exact stable_add (stable_add (stable_add (const_mem m3) (first_mem mid))
      (mono_mem m5 2)) (mono_mem top 3)
  · rw [total_E₄]
    exact stable_add (stable_add (const_mem m4) (first_mem (V.mul_mem mc m4))) (mono_mem top 2)
  · rw [total_E₅]
    exact stable_add (const_mem m5) (first_mem top)

theorem stable_all (a : Z) (ha : a ∈ V) : stable (total a) := by
  change a ∈ Subring.closure generators at ha
  induction ha using Subring.closure_induction with
  | mem a ha => exact stable_gen a ha
  | zero => rw [map_zero]; simpa only [map_zero] using const_mem V.zero_mem
  | one => rw [map_one]; simpa only [map_one] using const_mem V.one_mem
  | add x y _ _ hx hy => rw [map_add]; exact stable_add hx hy
  | neg x _ hx =>
    intro k
    rw [map_neg, coeff_neg]
    exact V.neg_mem (hx k)
  | mul x y _ _ hx hy =>
    intro k
    rw [map_mul, coeff_mul]
    exact V.sum_mem fun t _ => V.mul_mem (hx t.1) (hy t.2)

/-- この部分環上で構成した余次元 k の演算。 -/
def Sq (k : ℕ) : V →+ V where
  toFun x := ⟨(total x.val).coeff k, stable_all _ x.property k⟩
  map_zero' := by
    apply Subtype.ext
    change (total 0).coeff k = 0
    rw [map_zero, coeff_zero]
  map_add' a b := by
    apply Subtype.ext
    change (total (a.val + b.val)).coeff k = (total a.val).coeff k + (total b.val).coeff k
    rw [map_add, coeff_add]

theorem cartan (k : ℕ) (a b : V) :
    Sq k (a*b) = ∑ t ∈ Finset.antidiagonal k, Sq t.1 a * Sq t.2 b := by
  apply Subtype.ext
  change (total (a.val * b.val)).coeff k =
    V.subtype (∑ t ∈ Finset.antidiagonal k, Sq t.1 a * Sq t.2 b)
  rw [map_mul, coeff_mul, map_sum]
  rfl

def c : V := ⟨ξ,mc⟩
def e5 : V := ⟨E₅,m5⟩

theorem sq_one : Sq 1 e5 = c * e5 := by
  apply Subtype.ext
  change (total E₅).coeff (0+1) = ξ*E₅
  rw [total_E₅, coeff_add, coeff_C_succ, coeff_mul_X, coeff_C_zero, zero_add]

theorem sq_nonzero : Sq 1 e5 ≠ 0 := by
  rw [sq_one]
  intro h
  exact ξE₅_ne (congrArg V.subtype h)

end FlagRing

/-- 積対応による計算を旗の具体的な商環で検算する。
    係数環 ℤ からの還元を経た Sq¹(e₅) の像が構成した演算値と一致する。 -/
theorem Realization.evaluate {S : Type} [CommRing S] {c e : S} {sq : ℕ → S → S}
    (D : Realization c e sq) :
    D.flags.π (D.flags.f (sq 1 e)) = V.subtype (Sq 1 e5) := by
  obtain ⟨z,h⟩ := D.wu
  have hn : ((9-3-1 : ℕ)*c - (7-2-1 : ℕ)*c) = c := by
    simp
    ring
  rw [h, hn, map_add, map_add, map_mul D.flags.f, map_mul D.flags.π,
    D.flags.pull_c, D.flags.pull_e, map_mul D.flags.f, map_mul D.flags.π,
    map_ofNat, map_ofNat, two_zero, zero_mul, add_zero, sq_one]
  change ξ * (ξ * incl 4 (xW 4)) = ξ * E₅
  rw [E₅_flag]

end
end H4.SplitSq
end

/-! ## SchubertPair -/
section
/-!
# §3.1 補題 3 の次数による判定

W は分裂後の法 2 の Chow 環。指数を保つ旗の関数体に移った後の
整係数の制限、次数、特殊類の有理性を入力とする。補集合との交積を
長さの順に三角化し、有理類上で消える係数写像を構成する。
-/

namespace H4.Schubert
open Finset

abbrev indices (n : ℕ) := Icc 1 n
def Forbidden (h : ℕ) (J : Finset ℕ) : Prop := ∃ i ∈ J, i ≤ h

/-- 等方直線を順に選ぶ段階で指数が不変であること。
    `height i` は第 i 段の指数の底 2 の対数。 -/
theorem flag_index {n h : ℕ} (height : ℕ → ℕ) (initial : height 0 = h)
    (stable : ∀ i, i < n - h → 2 * height i + 3 ≤ 2 * (n-i) + 1 →
      height (i+1) = height i) (i : ℕ) (hi : i ≤ n - h) : height i = h := by
  induction i with
  | zero => exact initial
  | succ i ih =>
    have he := ih (by omega)
    exact (stable i hi (by omega)).trans he

/-- 指数の条件を満たす拡大上での交積。R は整係数 Chow 環、S は分裂後の
整係数 Chow 環。次数写像は最上次数以外では 0 とする。
`rat` の各元は拡大後に有理的になると仮定すれば足りる。 -/
structure Pairing (W : Type) [CommRing W] (x : ℕ → W) (rat : AddSubgroup W) (n h : ℕ) where
  R : Type
  S : Type
  [ringR : CommRing R]
  [ringS : CommRing S]
  res : R →+* S
  red : S →+* W
  X : ℕ → S
  special : ∀ i ∈ indices n, red (X i) = x i
  lift : ∀ w ∈ rat, ∃ a, red (res a) = w
  double : ∀ i ∈ indices n, ∃ a, res a = 2 * X i
  large : ∀ i ∈ indices n, h < i → ∃ a, res a = X i
  degree : S →+ ℤ
  modDegree : W →+ ZMod 2
  compatible : ∀ a, modDegree (red a) = (degree a : ZMod 2)
  divisible : ∀ a, (2 : ℤ)^h ∣ degree (res a)
  square : ∀ i ∈ indices n, x i * x i = x (2*i)
  overflow : ∀ i, n < i → x i = 0
  point : modDegree (∏ i ∈ indices n, x i) = 1
  short : ∀ J : Finset ℕ, J ⊆ indices n → J.card < n → modDegree (∏ i ∈ J, x i) = 0

attribute [instance] Pairing.ringR Pairing.ringS

namespace Pairing
variable {W : Type} [CommRing W] {x : ℕ → W} {rat : AddSubgroup W}
    {n h : ℕ} (D : Pairing W x rat n h)

include D in
/-- 重複があれば一つ取り除き、添字を倍にして繰り返す。 -/
theorem insert_factor (J : Finset ℕ) (hj : J ⊆ indices n) (i : ℕ) (hi : 0 < i) :
    x i * (∏ j ∈ J, x j) = 0 ∨ ∃ K : Finset ℕ, K ⊆ indices n ∧ K.card ≤ J.card + 1 ∧
      x i * (∏ j ∈ J, x j) = ∏ k ∈ K, x k := by
  induction J using Finset.strongInductionOn generalizing i with
  | _ J ih =>
    by_cases ho : n < i
    · left; rw [D.overflow _ ho, zero_mul]
    by_cases hm : i ∈ J
    · rw [← mul_prod_erase J x hm, ← mul_assoc, D.square i (hj hm)]
      rcases ih (J.erase i) (erase_ssubset hm) ((erase_subset _ _).trans hj) (2*i)
          (by omega) with he | ⟨K,hK,hc,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨K,hK,by rw [card_erase_of_mem hm] at hc; omega,he⟩
    · exact Or.inr ⟨insert i J, insert_subset (mem_Icc.mpr ⟨hi,by omega⟩) hj,
        by rw [card_insert_of_notMem hm], (prod_insert hm).symm⟩

include D in
theorem normalize (A B : Finset ℕ) (ha : A ⊆ indices n) (hb : B ⊆ indices n) :
    (∏ i ∈ A, x i) * (∏ i ∈ B, x i) = 0 ∨
      ∃ K : Finset ℕ, K ⊆ indices n ∧ K.card ≤ A.card + B.card ∧
        (∏ i ∈ A, x i) * (∏ i ∈ B, x i) = ∏ k ∈ K, x k := by
  induction A using Finset.induction_on with
  | empty => exact Or.inr ⟨B,hb,by simp,by simp⟩
  | @insert i A hi ih =>
    rw [prod_insert hi, mul_assoc]
    rcases ih ((subset_insert _ _).trans ha) with he | ⟨K,hK,hc,he⟩
    · left; rw [he,mul_zero]
    rw [he]
    rcases D.insert_factor K hK i (mem_Icc.mp (ha (mem_insert_self _ _))).1
        with h0 | ⟨L,hL,hl,e⟩
    · exact Or.inl h0
    · exact Or.inr ⟨L,hL,by rw [card_insert_of_notMem hi]; omega,e⟩

def test (J : Finset ℕ) : W →+ ZMod 2 :=
  D.modDegree.comp (AddMonoidHom.mulRight (∏ i ∈ indices n \ J, x i))

theorem diagonal (J : Finset ℕ) (hj : J ⊆ indices n) : D.test J (∏ i ∈ J, x i) = 1 := by
  change D.modDegree ((∏ i ∈ J, x i) * (∏ i ∈ indices n \ J, x i)) = _
  rw [mul_comm, prod_sdiff hj, D.point]

theorem offDiagonal (J I : Finset ℕ) (hj : J ⊆ indices n) (hi : I ⊆ indices n)
    (hc : I.card ≤ J.card) (hne : I ≠ J) : D.test J (∏ i ∈ I, x i) = 0 := by
  let B := indices n \ J
  have hb : B ⊆ indices n := sdiff_subset
  have hcB : B.card = n - J.card := by
    simp [B, card_sdiff_of_subset hj, indices, Nat.card_Icc]
  have hjn := card_le_card hj
  rw [indices, Nat.card_Icc] at hjn
  change D.modDegree ((∏ i ∈ I, x i) * (∏ i ∈ B, x i)) = _
  by_cases hlt : I.card < J.card
  · rcases D.normalize I B hi hb with he | ⟨K,hK,hcK,he⟩
    · rw [he,map_zero]
    · rw [he]; exact D.short K hK (by omega)
  obtain ⟨a, ha, hn⟩ := not_subset.mp (show ¬I ⊆ J from
    fun hh => hne (eq_of_subset_of_card_le hh (by omega)))
  have haB : a ∈ B := mem_sdiff.mpr ⟨hi ha,hn⟩
  rw [← mul_prod_erase I x ha, ← mul_prod_erase B x haB, mul_mul_mul_comm,
    D.square a (hi ha)]
  rcases D.normalize (I.erase a) (B.erase a) ((erase_subset _ _).trans hi)
      ((erase_subset _ _).trans hb) with he | ⟨K,hK,hcK,he⟩
  · rw [he,mul_zero,map_zero]
  rw [he]
  have hpos := (mem_Icc.mp (hi ha)).1
  rcases D.insert_factor K hK (2*a) (by omega) with e | ⟨L,hL,hl,e⟩
  · rw [e,map_zero]
  rw [e]
  apply D.short L hL
  rw [card_erase_of_mem ha,card_erase_of_mem haB] at hcK
  have := card_pos.mpr ⟨a,ha⟩
  have := card_pos.mpr ⟨a,haB⟩
  omega

/-- 小さい添字に限り 2 倍してから積をとる。 -/
theorem scaled (B : Finset ℕ) (hb : B ⊆ indices n) :
    ∃ a, D.res a = (2 : D.S) ^ (B ∩ indices h).card * ∏ i ∈ B, D.X i := by
  have hh (i : ℕ) (hi : i ∈ B) :
      ∃ a, D.res a = (if i ∈ indices h then 2 else 1) * D.X i := by
    by_cases hi' : i ∈ indices h
    · rw [if_pos hi']
      exact D.double _ (hb hi)
    · rw [if_neg hi', one_mul]
      have hp := (mem_Icc.mp (hb hi)).1
      exact D.large _ (hb hi) (by
        by_contra! hle
        exact hi' (mem_Icc.mpr ⟨hp, hle⟩))
  choose! f hf using hh
  refine ⟨∏ i ∈ B, f i, ?_⟩
  rw [map_prod, prod_congr rfl hf, prod_mul_distrib,
    prod_ite_mem B (indices h) (fun _ => (2 : D.S)), prod_const]

theorem allowed_lift (B : Finset ℕ) (hb : B ⊆ indices n) (hB : ¬Forbidden h B) :
    ∃ a, D.red (D.res a) = ∏ i ∈ B, x i := by
  obtain ⟨a,ha⟩ := D.scaled B hb
  have hem : B ∩ indices h = ∅ := by
    ext i
    simp only [mem_inter, notMem_empty, iff_false]
    exact fun h' => hB ⟨i,h'.1,(mem_Icc.mp h'.2).2⟩
  refine ⟨a, ?_⟩
  rw [ha, hem, card_empty, pow_zero, one_mul, map_prod]
  exact prod_congr rfl fun i hi => D.special i (hb hi)

/-- J が禁止添字を含むとき、補集合を有理化する 2 の冪は指数より真に小さい。 -/
theorem exponent_lt {J : Finset ℕ} (hj : J ⊆ indices n) (bad : Forbidden h J) :
    ((indices n \ J) ∩ indices h).card < h := by
  obtain ⟨i,hi,hle⟩ := bad
  have hh : i ∈ indices h := mem_Icc.mpr ⟨(mem_Icc.mp (hj hi)).1,hle⟩
  have hs : (indices n \ J) ∩ indices h ⊂ indices h :=
    (ssubset_iff_of_subset inter_subset_right).mpr
      ⟨i,hh,fun he => (mem_sdiff.mp (mem_inter.mp he).1).2 hi⟩
  simpa [indices, Nat.card_Icc] using card_lt_card hs

theorem test_zero (J : Finset ℕ) (hj : J ⊆ indices n) (bad : Forbidden h J) (a : D.R) :
    D.test J (D.red (D.res a)) = 0 := by
  let B := indices n \ J
  let k := (B ∩ indices h).card
  have hk : k < h := exponent_lt hj bad
  have hb : B ⊆ indices n := sdiff_subset
  obtain ⟨b,he⟩ := D.scaled B hb
  let y := D.res a * ∏ i ∈ B, D.X i
  have he' : D.res (a*b) = (2^k : ℤ) • y := by
    rw [map_mul, he, zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat, mul_left_comm]
  have hd : (2:ℤ)^(k+1) ∣ D.degree (D.res (a*b)) :=
    (pow_dvd_pow _ hk).trans (D.divisible _)
  rw [he', map_zsmul, zsmul_eq_mul, Int.cast_id, pow_succ] at hd
  have hd' := (mul_dvd_mul_iff_left (pow_ne_zero k (by decide : (2:ℤ) ≠ 0))).mp hd
  have hr : D.red y = D.red (D.res a) * ∏ i ∈ B, x i := by
    unfold y
    rw [map_mul, map_prod]
    exact congrArg (D.red (D.res a) * ·) (prod_congr rfl fun i hi => D.special i (hb hi))
  change D.modDegree (D.red (D.res a) * ∏ i ∈ B, x i) = 0
  rw [← hr, D.compatible, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using hd'

include D in
/-- 補題 3。許される単項式の整係数リフトを引き、残りの最大長の項を検出する。 -/
theorem allowed_support (F : Finset (Finset ℕ)) (hF : ∀ I ∈ F, I ⊆ indices n)
    (hr : (∑ I ∈ F, ∏ i ∈ I, x i) ∈ rat) : ∀ I ∈ F, ¬Forbidden h I := by
  classical
  intro I hi hbad
  let G := F.filter (Forbidden h)
  obtain ⟨J,hj,hm⟩ := exists_max_image G Finset.card ⟨I,mem_filter.mpr ⟨hi,hbad⟩⟩
  have hjF := (mem_filter.mp hj).1
  have hJ := hF J hjF
  have hbadJ := (mem_filter.mp hj).2
  obtain ⟨a,ha⟩ := D.lift _ hr
  let A := F \ G
  have allowed (K : Finset ℕ) (hK : K ∈ A) : ∃ b, D.red (D.res b) = ∏ i ∈ K, x i := by
    obtain ⟨hK1,hK2⟩ := mem_sdiff.mp hK
    exact D.allowed_lift K (hF K hK1) (fun he => hK2 (mem_filter.mpr ⟨hK1,he⟩))
  choose! b hb using allowed
  have rem : D.red (D.res (a - ∑ K ∈ A, b K)) = ∑ K ∈ G, ∏ i ∈ K, x i := by
    rw [map_sub, map_sub, ha, map_sum, map_sum, sum_congr rfl hb,
      ← sum_sdiff (show G ⊆ F from filter_subset _ _), add_sub_cancel_left]
  have hz := D.test_zero J hJ hbadJ (a - ∑ K ∈ A, b K)
  rw [rem,map_sum,sum_eq_single_of_mem J hj, D.diagonal J hJ] at hz
  · exact one_ne_zero hz
  · exact fun K hk hne => D.offDiagonal J K hJ (hF K (mem_filter.mp hk).1) (hm K hk) hne

include D in
/-- 基底の双対写像を仮定せず、長い禁止単項式の寄与を順に取り除く。
    許される単項式は有理性と次数の整除関係によって最初から消える。 -/
theorem forbidden_coefficient (J : Finset ℕ) (hj : J ⊆ indices n) (bad : Forbidden h J) :
    ∃ p : W →+ ZMod 2, (∀ w ∈ rat, p w = 0) ∧
      ∀ I : Finset ℕ, I ⊆ indices n → p (∏ i ∈ I, x i) = if I = J then 1 else 0 := by
  classical
  generalize hm : n - J.card = m
  induction m using Nat.strong_induction_on generalizing J with
  | h m ih =>
    let F := (indices n).powerset.filter (fun K => J.card < K.card ∧ Forbidden h K)
    have haux (K : Finset ℕ) (hk : K ∈ F) :
        ∃ p : W →+ ZMod 2, (∀ w ∈ rat, p w = 0) ∧
          ∀ I : Finset ℕ, I ⊆ indices n → p (∏ i ∈ I, x i) = if I = K then 1 else 0 := by
      obtain ⟨hkn, hlt, hforb⟩ := mem_filter.mp hk
      have hK := mem_powerset.mp hkn
      have hle := card_le_card hK
      rw [indices,Nat.card_Icc] at hle
      exact ih (n-K.card) (by omega) K hK hforb rfl
    choose! p hp using haux
    let g (w : W) := ∑ K ∈ F, D.test J (∏ i ∈ K, x i) * p K w
    let f : W →+ ZMod 2 := AddMonoidHom.mk' g (by
      intro a b
      simp only [g,map_add,mul_add,sum_add_distrib])
    refine ⟨D.test J - f, ?_, ?_⟩
    · intro w hw
      obtain ⟨a,ha⟩ := D.lift w hw
      have hw0 : D.test J w = 0 := ha ▸ D.test_zero J hj bad a
      have hf : f w = 0 := sum_eq_zero fun K hk =>
        mul_eq_zero_of_right _ ((hp K hk).1 w hw)
      rw [AddMonoidHom.sub_apply,hw0,hf,sub_zero]
    · intro I hi
      have hf : f (∏ i ∈ I, x i) =
          if I ∈ F then D.test J (∏ i ∈ I, x i) else 0 := by
        change g _ = _
        unfold g
        by_cases hI : I ∈ F
        · rw [sum_eq_single_of_mem I hI, if_pos hI, (hp I hI).2 I hi, if_pos rfl, mul_one]
          intro K hk hne
          rw [(hp K hk).2 I hi, if_neg (Ne.symm hne), mul_zero]
        · rw [if_neg hI]
          apply sum_eq_zero
          intro K hk
          have hne : I ≠ K := fun he => hI (he.symm ▸ hk)
          rw [(hp K hk).2 I hi, if_neg hne, mul_zero]
      rw [AddMonoidHom.sub_apply, hf]
      by_cases he : I = J
      · subst I
        have hn : J ∉ F := fun hJ => (lt_irrefl J.card) (mem_filter.mp hJ).2.1
        rw [if_neg hn, sub_zero, D.diagonal J hj, if_pos rfl]
      rw [if_neg he]
      by_cases hI : I ∈ F
      · rw [if_pos hI,sub_self]
      rw [if_neg hI, sub_zero]
      by_cases hc : I.card ≤ J.card
      · exact D.offDiagonal J I hj hi hc he
      have ha : ¬Forbidden h I :=
        fun hbad => hI (mem_filter.mpr ⟨mem_powerset.mpr hi, lt_of_not_ge hc, hbad⟩)
      obtain ⟨a,he⟩ := D.allowed_lift I hi ha
      rw [← he, D.test_zero J hj bad a]


/-- 補題 4 では J の各添字を 1 小さくしたものが現れる。 -/
def shift (J : Finset ℕ) := J.image (fun j => j-1)

theorem shift_subset {J : Finset ℕ} (hj : ∀ j ∈ J, 2 ≤ j ∧ j ≤ n+1) :
    shift J ⊆ indices n := by
  intro i hi
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hi
  have := hj j hj'
  exact mem_Icc.mpr (by omega)

theorem shift_prod {J : Finset ℕ} (hj : ∀ j ∈ J, 2 ≤ j ∧ j ≤ n+1) :
    (∏ i ∈ shift J, x i) = ∏ j ∈ J, x (j-1) := by
  apply prod_image
  intro a ha b hb he
  have h1 := hj a ha
  have h2 := hj b hb
  dsimp at he
  omega

theorem unshift {J : Finset ℕ} (hj : ∀ j ∈ J, 2 ≤ j ∧ j ≤ n+1) :
    (shift J).image (· + 1) = J := by
  rw [shift, image_image]
  refine (image_congr (g := id) ?_).trans image_id
  intro a ha
  have := hj a ha
  dsimp
  omega

include D in
theorem shifted (J : Finset ℕ) (hj : ∀ j ∈ J, 2 ≤ j ∧ j ≤ n+1)
    (bad : ¬ ∀ j ∈ J, h+2 ≤ j) :
    ∃ p : W →+ ZMod 2, (∀ w ∈ rat, p w = 0) ∧
      ∀ I : Finset ℕ, (∀ i ∈ I, 2 ≤ i ∧ i ≤ n+1) →
        p (∏ i ∈ I, x (i-1)) = if J = I then 1 else 0 := by
  have hb : Forbidden h (shift J) := by
    push Not at bad
    obtain ⟨j,hj',ht⟩ := bad
    exact ⟨j-1,mem_image.mpr ⟨j,hj',rfl⟩,by omega⟩
  obtain ⟨p,hp,he⟩ := D.forbidden_coefficient _ (shift_subset hj) hb
  refine ⟨p,hp,fun I hi => ?_⟩
  rw [← shift_prod (x := x) hi, he _ (shift_subset hi)]
  have heq : shift I = shift J ↔ J = I := by
    constructor
    · intro e
      exact (unshift hj).symm.trans ((congrArg (Finset.image (· + 1)) e.symm).trans (unshift hi))
    · rintro rfl
      rfl
  rw [if_congr heq rfl rfl]

section Polynomial
open Polynomial

/-- 補題 4 の許される単項式の引き戻しの各係数が有理的であること。
    `rat` は旗の関数体上での有理像とする。 -/
theorem geometric (hr : ∀ a, D.red (D.res a) ∈ rat) (J : Finset ℕ)
    (ha : ∀ j ∈ J, h+2 ≤ j) (d k : ℕ) :
    ((Polynomial.X ^ d * ∏ j ∈ J,
      (C (x j) + C (x (j-1))*Polynomial.X) : W[X]).coeff k) ∈ rat := by
  let r := D.red.comp D.res
  have hlarge : ∀ i : ℕ, h < i → ∃ a, r a = x i := by
    intro i hi
    by_cases hl : i ≤ n
    · have hm : i ∈ indices n := mem_Icc.mpr ⟨by omega,hl⟩
      obtain ⟨a,he⟩ := D.large i hm hi
      exact ⟨a,by rw [show r a = D.red (D.res a) from rfl,he,D.special _ hm]⟩
    · exact ⟨0,by rw [_root_.map_zero,D.overflow _ (by omega)]⟩
  have hfactor (j : ℕ) (hj : j ∈ J) :
      ∃ p : D.R[X], Polynomial.map r p = C (x j) + C (x (j-1))*Polynomial.X := by
    have := ha j hj
    obtain ⟨a,h1⟩ := hlarge j (by omega)
    obtain ⟨b,h2⟩ := hlarge (j-1) (by omega)
    exact ⟨C a + C b*Polynomial.X,by simp [h1,h2]⟩
  choose! p hp using hfactor
  have e : Polynomial.map r (Polynomial.X ^ d * ∏ j ∈ J, p j) =
      Polynomial.X ^ d * ∏ j ∈ J, (C (x j) + C (x (j-1))*Polynomial.X) := by
    rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_prod,prod_congr rfl hp]
  rw [← e, coeff_map]
  exact hr _

end Polynomial

include D in
/-- 法 2 で添字集合全体の単項式が生成するという入力から、
    有理像に対する補題 3 の包含を得る。 -/
theorem rational_image
    (basis : ∀ w : W, ∃ F : Finset (Finset ℕ),
      (∀ I ∈ F, I ⊆ indices n) ∧ w = ∑ I ∈ F, ∏ i ∈ I, x i) (w : W) (hw : w ∈ rat) :
    ∃ F : Finset (Finset ℕ),
      (∀ I ∈ F, I ⊆ Icc (h+1) n) ∧ w = ∑ I ∈ F, ∏ i ∈ I, x i := by
  obtain ⟨F, hF, rfl⟩ := basis w
  refine ⟨F, ?_, rfl⟩
  intro I hi j hj
  have hgt : h < j := lt_of_not_ge (fun he => D.allowed_support F hF hw I hi ⟨j,hj,he⟩)
  exact mem_Icc.mpr ⟨hgt, (mem_Icc.mp (hF I hi hj)).2⟩

end Pairing
end H4.Schubert
end

/-! ## Submaximal -/
section
/-!
# 補題4、式 (3) の最高次係数

ξ の最高次係数を取り、最大直交グラスマン多様体における有理像の制約を
一段下の直交グラスマン多様体に移す。長さが n 未満なので、射影束の関係式で
高次の項を低次に書き換える必要はない。
-/
open Polynomial
noncomputable section
namespace H4.Submaximal
open Steenrod

variable {W : Type} [CommRing W] (x : ℕ → W)

def len (p : Index) := p.1 + p.2.card
def valid (n : ℕ) (p : Index) := len p < n ∧ ∀ j ∈ p.2, 2 ≤ j ∧ j ≤ n+1
def allowed (h : ℕ) (p : Index) := ∀ j ∈ p.2, h+2 ≤ j
def factors (J : Finset ℕ) := ∏ j ∈ J, (C (x j) + C (x (j-1))*X)
def pull (p : Index) : W[X] := X ^ p.1 * factors x p.2

theorem factors_high (J : Finset ℕ) (t : ℕ) (h : J.card < t) :
    (factors x J).coeff t = 0 := by
  induction J using Finset.induction_on generalizing t with
  | empty => simp [factors, coeff_one, show t ≠ 0 by omega]
  | @insert j J hj ih =>
    rw [Finset.card_insert_of_notMem hj] at h
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    rw [factors, Finset.prod_insert hj, ← factors, add_mul, mul_assoc, coeff_add,
        coeff_C_mul, coeff_C_mul, coeff_X_mul, ih _ (by omega), ih _ (by omega)]
    ring

theorem factors_top (J : Finset ℕ) :
    (factors x J).coeff J.card = ∏ j ∈ J, x (j-1) := by
  induction J using Finset.induction_on with
  | empty => simp [factors]
  | @insert j J hj ih =>
    rw [Finset.card_insert_of_notMem hj, factors, Finset.prod_insert hj, ← factors,
      add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul,
      factors_high x J _ (by omega), ih, Finset.prod_insert hj, mul_zero, zero_add]

theorem high (p : Index) (t : ℕ) (h : len p < t) : (pull x p).coeff t = 0 := by
  unfold len at h
  rw [pull, coeff_X_pow_mul', if_pos (by omega), factors_high x p.2 _ (by omega)]

theorem top (p : Index) : (pull x p).coeff (len p) = ∏ j ∈ p.2, x (j-1) := by
  rw [len, pull, add_comm, coeff_X_pow_mul, factors_top]

/-- Degree functionals on the maximal Grassmannian, indexed by J+1.
    Their vanishing on rational classes is the input of Lemma 3. -/
structure Test (n h : ℕ) where
  W : Type
  [ring : CommRing W]
  x : ℕ → W
  rational : AddSubgroup W
  pairing : Schubert.Pairing W x rational n h
  image : ∀ a, pairing.red (pairing.res a) ∈ rational

attribute [instance] Test.ring

namespace Test
variable {n h : ℕ} (D : Test n h)

theorem separate (p : Index) (vp : valid n p) (bad : ¬ allowed h p) :
    ∃ f : D.W →+ ZMod 2, (∀ w ∈ D.rational, f w = 0) ∧
      ∀ q, valid n q → f (∏ j ∈ q.2, D.x (j-1)) = if p.2 = q.2 then 1 else 0 := by
  obtain ⟨f,hf,he⟩ := D.pairing.shifted _ vp.2 bad
  exact ⟨f,hf,fun q vq => he _ vq.2⟩

def rationalPull (T : Finset Index) :=
  ∀ k, k < n → (∑ p ∈ T, (pull D.x p).coeff k) ∈ D.rational

theorem restrict (T : Finset Index) (v : ∀ p ∈ T, valid n p) (a : D.rationalPull T) :
    ∀ p ∈ T, allowed h p := by
  classical
  intro p hp
  by_contra hn
  let B := T.filter (fun q => ¬ allowed h q)
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image B len ⟨p,Finset.mem_filter.mpr ⟨hp,hn⟩⟩
  obtain ⟨huT,hn'⟩ := Finset.mem_filter.mp hu
  have vu := v u huT
  obtain ⟨f,hf,delta⟩ := D.separate u vu hn'
  have hz := hf _ (a (len u) vu.1)
  rw [map_sum, Finset.sum_eq_single_of_mem u huT, top, delta u vu, if_pos rfl] at hz
  · exact one_ne_zero hz
  intro w hw hne
  have vw := v w hw
  by_cases ok : allowed h w
  · exact hf _ (D.pairing.geometric D.image w.2 ok w.1 (len u))
  rcases (hm w (Finset.mem_filter.mpr ⟨hw,ok⟩)).lt_or_eq with hl|he
  · rw [high _ _ _ hl, map_zero]
  have hJ : u.2 ≠ w.2 := by
    intro heq
    apply hne
    unfold len at he
    rw [heq] at he
    exact Prod.ext (Nat.add_right_cancel he) heq.symm
  rw [← he, top, delta w vw, if_neg hJ]

end Test
end H4.Submaximal
end
end

/-! ## Flag15 -/
section
/-!
# 15 変数の場合の分裂型の旗と特殊類の演算

分裂型 Fl(6,7;15) の表示に対応する
𝔽₂[u,v,w,z,ξ]/(u⁸,v⁴,w²,z²,ξ⁷) を構成する。
OGr(7,15) の生成元は x₁=u, x₂=u², x₃=v, x₄=u⁴, x₅=w, x₆=v², x₇=z。
OGr(6,15) の生成元の像は c₁=ξ と eⱼ=xⱼ+ξxⱼ₋₁。
以下で X は演算の次数を表す変数。Vishik, Prop. 2.9、
Karpenko, Some additional material, (1.1) 参照。

この環と演算についての計算には幾何学的仮定を使わない。実際の Chow 環の
幾何学的な表示と、そこで構成される演算との同定は別途必要である。
-/

open Polynomial
open H4.SplitSq.FlagRing (Trunc incl gen vanish extend extend_incl extend_gen)
noncomputable section
namespace H4.Flag15

set_option maxHeartbeats 800000

abbrev A := Trunc (ZMod 2) 8
abbrev B := Trunc A 4
abbrev D := Trunc B 2
abbrev W := Trunc D 2
abbrev Z := Trunc W 7

def u : Z := incl 7 (incl 2 (incl 2 (incl 4 (gen (ZMod 2) 8))))
def v : Z := incl 7 (incl 2 (incl 2 (gen A 4)))
def w : Z := incl 7 (incl 2 (gen B 2))
def z : Z := incl 7 (gen D 2)
def ξ : Z := gen W 7

theorem u8 : u^8 = 0 := by simp only [u, ← map_pow, vanish, map_zero]
theorem v4 : v^4 = 0 := by simp only [v, ← map_pow, vanish, map_zero]
theorem w2 : w^2 = 0 := by simp only [w, ← map_pow, vanish, map_zero]
theorem z2 : z^2 = 0 := by simp only [z, ← map_pow, vanish, map_zero]
theorem ξ7 : ξ^7 = 0 := vanish 7

def constants : ZMod 2 →+* Z :=
  (incl 7).comp <| (incl 2).comp <| (incl 2).comp <| (incl 4).comp <| incl 8

theorem two : (2 : Z) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg constants (by decide : (2 : ZMod 2) = 0)

theorem twoP : (2 : Z[X]) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : Z →+* Z[X]) two

section Powers
variable {R : Type} [CommRing R]
private theorem twist_nil (a : R) (n : ℕ) (h : a^n = 0) :
    (C a + C (a^2) * X)^n = 0 := by
  have he : C a + C (a^2) * X = C a * (1+C a*X) := by rw [map_pow]; ring
  rw [he,mul_pow, ← map_pow, h, map_zero, zero_mul]

private theorem sq_add (ht : (2:R) = 0) (a b : R) : (a+b)^2 = a^2+b^2 := by
  rw [add_sq,ht,zero_mul,zero_mul,add_zero]

private theorem sq_poly (ht : (2:R[X]) = 0) (a b c : R) :
    (C a + C b*X + C c*X^2 + C (a^2)*X^3)^2 =
    C (a^2) + C (b^2)*X^2 + C (c^2)*X^4 + C (a^4)*X^6 := by
  rw [sq_add ht, sq_add ht, sq_add ht]
  simp only [map_pow]
  ring

private theorem sq_short (ht : (2:R[X]) = 0) (a b : R) :
    (C a + C b*X)^2 = C (a^2)+C (b^2)*X^2 := by
  rw [sq_add ht, mul_pow, map_pow, map_pow]

private theorem sq_even (ht : (2:R[X]) = 0) (a b : R) :
    (C a + C b*X^2)^2 = C (a^2)+C (b^2)*X^4 := by
  rw [sq_add ht, mul_pow, map_pow, map_pow, ← pow_mul]

end Powers

def s1 : Z[X] := C u + C (u^2)*X
def s3 : Z[X] := C v + C (u^4)*X + C w*X^2 + C (v^2)*X^3
def s5 : Z[X] := C w + C (v^2)*X

theorem s3_sq : s3^2 = C (v^2) := by
  rw [s3, sq_poly twoP, ← pow_mul, show 4*2 = 8 by rfl, u8, v4, w2]
  simp

theorem s5_sq : s5^2 = 0 := by
  rw [s5, sq_short twoP, ← pow_mul, show 2*2 = 4 by rfl, v4, w2]
  simp

def actA : A →+* Z[X] := extend 8 (C.comp constants) s1 (twist_nil _ _ u8)
def actB : B →+* Z[X] := extend 4 actA s3 (by
  change s3^(2*2) = 0
  rw [pow_mul s3 2 2, s3_sq, ← map_pow, ← pow_mul,
    show 2*2 = 4 by rfl, v4, map_zero])
def actD : D →+* Z[X] := extend 2 actB s5 s5_sq
def actW : W →+* Z[X] := extend 2 actD (C z) (by rw [← map_pow, z2, map_zero])

/-- 五つの冪零関係を保つ総演算。 -/
def total : Z →+* Z[X] :=
  extend 7 actW (C ξ + C (ξ^2)*X) (twist_nil _ _ ξ7)

theorem total_ξ : total ξ = C ξ + C (ξ^2)*X := by
  change total (gen W 7) = _
  rw [total, extend_gen]
theorem total_u : total u = s1 := by
  erw [u,total,extend_incl,actW,extend_incl,actD,extend_incl,actB,extend_incl,actA,extend_gen]
theorem total_v : total v = s3 := by
  rw [v,total,extend_incl,actW,extend_incl,actD,extend_incl,actB,extend_gen]
theorem total_w : total w = s5 := by
  rw [w,total,extend_incl,actW,extend_incl,actD,extend_gen]
theorem total_z : total z = C z := by
  change total (incl 7 (gen D 2)) = _
  rw [total,extend_incl,actW,extend_gen]
theorem total_u2 : total (u^2) = C (u^2) + C (u^4)*X^2 := by
  rw [map_pow,total_u,s1,sq_short twoP,← pow_mul]
theorem total_u4 : total (u^4) = C (u^4) := by
  rw [show u^4 = (u^2)^2 by ring, map_pow total, total_u2, sq_even twoP,
    ← pow_mul u 4 2, show 4*2 = 8 by rfl, u8, map_zero,zero_mul,add_zero]
theorem total_v2 : total (v^2) = C (v^2) := by rw [map_pow,total_v,s3_sq]

def Sq (k : ℕ) (a : Z) : Z := (total a).coeff k

theorem cartan (k : ℕ) (a b : Z) :
    Sq k (a*b) = ∑ t ∈ Finset.antidiagonal k, Sq t.1 a * Sq t.2 b := by
  rw [Sq, map_mul, coeff_mul]
  rfl

def e₂ := u^2 + ξ*u
def e₃ := v + ξ*u^2
def e₄ := u^4 + ξ*v
def e₅ := w + ξ*u^4
def e₆ := v^2 + ξ*w
def e₇ := z + ξ*v^2
def e₈ := ξ*z

private theorem pair (a b d : Z) : (a + ξ*b) + ξ*(b + ξ*d) = a + ξ^2*d := by
  calc
    _ = a + 2*(ξ*b) + ξ^2*d := by ring
    _ = _ := by rw [two, zero_mul, add_zero]

theorem even4 : e₄ + ξ*e₃ = u^4 + ξ^2*u^2 := pair _ _ _
theorem even6 : e₆ + ξ*e₅ = v^2 + ξ^2*u^4 := pair _ _ _
theorem even8 : e₈ + ξ*e₇ = ξ^2*v^2 := by
  simpa only [zero_add, e₈, e₇] using pair 0 z (v^2)

/-- 以下で、各 Xᵏ の係数は特殊類に作用する Sqᵏ の値。 -/
theorem total_e₂ : total e₂ = C e₂ + C (ξ*e₂)*X + C (e₄+ξ*e₃)*X^2 := by
  rw [even4,e₂,map_add total,map_mul total,total_u2,total_ξ,total_u,s1]
  simp only [map_add,map_mul,map_pow]
  ring

theorem total_e₃ : total e₃ = C e₃ + C (e₄+ξ*e₃)*X + C e₅*X^2 + C (e₆+ξ*e₅)*X^3 := by
  rw [even4,even6,e₃,map_add total,map_mul total,total_v,total_ξ,total_u2,s3,e₅]
  simp only [map_add,map_mul,map_pow]
  ring

theorem total_e₄ : total e₄ = C e₄ + C (ξ*e₄)*X + C (ξ*e₅)*X^2 +
    C (ξ*e₆)*X^3 + C (e₈+ξ*e₇)*X^4 := by
  rw [even8,e₄,map_add total,map_mul total,total_u4,total_ξ,total_v,s3,e₅,e₆]
  simp only [map_add,map_mul,map_pow]
  ring

theorem total_e₅ : total e₅ = C e₅ + C (e₆+ξ*e₅)*X := by
  rw [even6,e₅,map_add total,map_mul total,total_w,total_ξ,total_u4,s5]
  simp only [map_add,map_mul,map_pow]
  ring

theorem total_e₆ : total e₆ = C e₆ + C (ξ*e₆)*X + C (e₈+ξ*e₇)*X^2 := by
  rw [even8,e₆,map_add total,map_mul total,total_v2,total_ξ,total_w,s5]
  simp only [map_add,map_mul,map_pow]
  ring

theorem total_e₇ : total e₇ = C e₇ + C (e₈+ξ*e₇)*X := by
  rw [even8,e₇,map_add total,map_mul total,total_z,total_ξ,total_v2]
  simp only [map_add,map_mul,map_pow]
  ring

theorem total_e₈ : total e₈ = C e₈ + C (ξ*e₈)*X := by
  rw [e₈,map_mul total,total_ξ,total_z]
  simp only [map_mul,map_pow]
  ring

theorem sq1_e₅ : Sq 1 e₅ = e₆ + ξ*e₅ := by
  rw [Sq,total_e₅,coeff_add,coeff_C_succ,coeff_mul_X,coeff_C_zero,zero_add]

theorem sq_high_e₅ (k : ℕ) : Sq (k+2) e₅ = 0 := by
  rw [Sq,total_e₅,coeff_add,coeff_C_succ,coeff_mul_X,coeff_C_succ,zero_add]


/-- 分裂した V=OGr(6,15) の引き戻しを表す部分環。
    総演算の係数がすべてこの中にあることを以下で示す。 -/
def generators : Set Z := {ξ, e₂, e₃, e₄, e₅, e₆, e₇, e₈}
def V : Subring Z := Subring.closure generators

theorem mc : ξ ∈ V := Subring.subset_closure (by simp [generators])
theorem m2 : e₂ ∈ V := Subring.subset_closure (by simp [generators])
theorem m3 : e₃ ∈ V := Subring.subset_closure (by simp [generators])
theorem m4 : e₄ ∈ V := Subring.subset_closure (by simp [generators])
theorem m5 : e₅ ∈ V := Subring.subset_closure (by simp [generators])
theorem m6 : e₆ ∈ V := Subring.subset_closure (by simp [generators])
theorem m7 : e₇ ∈ V := Subring.subset_closure (by simp [generators])
theorem m8 : e₈ ∈ V := Subring.subset_closure (by simp [generators])
def stable (p : Z[X]) : Prop := ∀ k : ℕ, p.coeff k ∈ V

theorem const_mem {a : Z} (h : a ∈ V) : stable (C a) := by
  intro k
  rw [coeff_C]
  split
  · exact h
  · exact V.zero_mem

theorem mono_mem {a : Z} (h : a ∈ V) (r : ℕ) : stable (C a * X ^ r) := by
  intro k
  rw [coeff_C_mul_X_pow]
  split
  · exact h
  · exact V.zero_mem

theorem first_mem {a : Z} (h : a ∈ V) : stable (C a * X) := by
  simpa only [pow_one] using mono_mem h 1

theorem stable_add {p q : Z[X]} (hp : stable p) (hq : stable q) : stable (p+q) := by
  intro k
  rw [coeff_add]
  exact V.add_mem (hp k) (hq k)


theorem stable_gen (a : Z) (ha : a ∈ generators) : stable (total a) := by
  have d4 := V.add_mem m4 (V.mul_mem mc m3)
  have d6 := V.add_mem m6 (V.mul_mem mc m5)
  have d8 := V.add_mem m8 (V.mul_mem mc m7)
  simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [total_ξ]
    exact stable_add (const_mem mc) (first_mem (V.pow_mem mc 2))
  · rw [total_e₂]
    exact stable_add (stable_add (const_mem m2) (first_mem (V.mul_mem mc m2))) (mono_mem d4 2)
  · rw [total_e₃]
    exact stable_add (stable_add (stable_add (const_mem m3) (first_mem d4))
      (mono_mem m5 2)) (mono_mem d6 3)
  · rw [total_e₄]
    exact stable_add (stable_add (stable_add (stable_add (const_mem m4)
      (first_mem (V.mul_mem mc m4))) (mono_mem (V.mul_mem mc m5) 2))
      (mono_mem (V.mul_mem mc m6) 3)) (mono_mem d8 4)
  · rw [total_e₅]
    exact stable_add (const_mem m5) (first_mem d6)
  · rw [total_e₆]
    exact stable_add (stable_add (const_mem m6) (first_mem (V.mul_mem mc m6))) (mono_mem d8 2)
  · rw [total_e₇]
    exact stable_add (const_mem m7) (first_mem d8)
  · rw [total_e₈]
    exact stable_add (const_mem m8) (first_mem (V.mul_mem mc m8))

theorem stable_all (a : Z) (ha : a ∈ V) : stable (total a) := by
  change a ∈ Subring.closure generators at ha
  induction ha using Subring.closure_induction with
  | mem a ha => exact stable_gen a ha
  | zero => rw [map_zero]; simpa only [map_zero] using const_mem V.zero_mem
  | one => rw [map_one]; simpa only [map_one] using const_mem V.one_mem
  | add x y _ _ hx hy => rw [map_add]; exact stable_add hx hy
  | neg x _ hx =>
    intro k
    rw [map_neg, coeff_neg]
    exact V.neg_mem (hx k)
  | mul x y _ _ hx hy =>
    intro k
    rw [map_mul, coeff_mul]
    exact V.sum_mem fun t _ => V.mul_mem (hx t.1) (hy t.2)

/-- この部分環上で構成した余次元 k の演算。 -/
def onV (k : ℕ) : V →+ V where
  toFun x := ⟨(total x.val).coeff k, stable_all _ x.property k⟩
  map_zero' := by
    apply Subtype.ext
    change (total 0).coeff k = 0
    rw [map_zero, coeff_zero]
  map_add' a b := by
    apply Subtype.ext
    change (total (a.val + b.val)).coeff k = (total a.val).coeff k + (total b.val).coeff k
    rw [map_add, coeff_add]

theorem cartan_V (k : ℕ) (a b : V) :
    onV k (a*b) = ∑ t ∈ Finset.antidiagonal k, onV t.1 a * onV t.2 b := by
  apply Subtype.ext
  change (total (a.val * b.val)).coeff k =
    V.subtype (∑ t ∈ Finset.antidiagonal k, onV t.1 a * onV t.2 b)
  rw [map_mul, coeff_mul, map_sum]
  rfl


open H4.SplitSq.FlagRing (term_ne incl_ne)

private theorem variable_ne {R : Type} [CommRing R] (h : (1:R) ≠ 0)
    (n : ℕ) (hn : 1 < n) : gen R n ≠ 0 := by
  simpa only [map_one,one_mul,pow_one] using term_ne hn h

private theorem trunc_nonzero {R : Type} [CommRing R] (h : (1:R) ≠ 0)
    (n : ℕ) (hn : 0 < n) : (1 : Trunc R n) ≠ 0 := by
  simpa only [map_one] using incl_ne hn h

theorem ξe₈_ne : ξ*e₈ ≠ 0 := by
  have a := trunc_nonzero (by decide : (1 : ZMod 2) ≠ 0) 8 (by decide)
  have b := trunc_nonzero a 4 (by decide)
  have d := trunc_nonzero b 2 (by decide)
  have hz := variable_ne d 2 (by decide)
  rw [e₈, ← mul_assoc, ← pow_two, mul_comm]
  exact term_ne (by decide) hz

theorem e₈_ne : e₈ ≠ 0 := by
  intro h
  exact ξe₈_ne (by rw [h,mul_zero])

theorem sq1_e₈ : Sq 1 e₈ = ξ*e₈ := by
  rw [Sq,total_e₈,coeff_add,coeff_C_succ,coeff_mul_X,coeff_C_zero,zero_add]

/-- Sq³(e₅)=0。一方 Sq² ∘ Sq¹ には e₈ 以外の項も現れる。 -/
theorem sq2_sq1_e₅ : Sq 2 (Sq 1 e₅) = e₈ + ξ*e₇ + ξ^2*e₆ + ξ^3*e₅ := by
  rw [sq1_e₅, Sq, even6, map_add total, total_v2, map_mul total, map_pow total,
    total_ξ, total_u4, sq_short twoP]
  rw [add_mul, ← map_mul, mul_right_comm _ (X^2), ← map_mul, coeff_add, coeff_add,
    coeff_C_succ, coeff_C_succ, zero_add, zero_add, coeff_C_mul_X_pow, if_pos rfl]
  rw [even8,e₆,e₅]
  linear_combination -(ξ^2 * v^2 + ξ^3*w) * two

theorem sq2_sq1_ne : Sq 2 (Sq 1 e₅) ≠ 0 := by
  have hu : gen (ZMod 2) 8 ^ 4 ≠ 0 :=
    H4.SplitSq.FlagRing.power_ne (by decide)
  have ha := incl_ne (n := 4) (by decide) hu
  have hb := incl_ne (n := 2) (by decide) ha
  have hd := incl_ne (n := 2) (by decide) hb
  have hm : u^4 * ξ^4 ≠ 0 := by
    simp only [u, ← map_pow]
    exact term_ne (by decide) hd
  rw [sq2_sq1_e₅, even8, e₆, e₅]
  have eq : ξ^2*v^2 + ξ^2*(v^2 + ξ*w) + ξ^3*(w + ξ*u^4) = u^4 * ξ^4 := by
    linear_combination (ξ^2*v^2 + ξ^3*w) * two
  rw [eq]
  exact hm

theorem sq1_e₅_ne : Sq 1 e₅ ≠ 0 := by
  intro h
  exact sq2_sq1_ne (by rw [h, Sq, map_zero, coeff_zero])

theorem e₅_ne : e₅ ≠ 0 := by
  intro h
  exact sq1_e₅_ne (by rw [h, Sq, map_zero, coeff_zero])

end H4.Flag15
end
end

/-! ## GeometricSq -/
section
/-!
# 補題6の最後の段をサイクルの商群で書く

V には 9 変数の二次形式に対する OGr(3,9)、X には 10 変数の形式の
二次超曲面を想定する。余次元 5 の一般点への制限、法 2 の核、特殊類への
演算、余次元 6 で使う非消滅を、別々の仮定として与える必要はない。
-/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Geometry
open Generic.Cycles Steenrod

structure Pair where
  base : Scheme.{0}
  X : Scheme.{0}
  V : Scheme.{0}
  splitV : Scheme.{0}
  [integral : IsIntegral X]
  p : X ⟶ base
  v : V ⟶ base

attribute [instance] Pair.integral

namespace Pair
variable (d : Pair)
abbrev U := ↥(degree d.V 0 6)
abbrev P := ↥(degree (total d.p d.v) 2 5)
abbrev G := ↥(degree (fiber d.p d.v) 2 5)
abbrev generic : d.P →+ d.G := resDegree d.p d.v 2 5
theorem onto : Function.Surjective d.generic := resDegree_surjective d.p d.v 2 5
end Pair

/-- The intersection rings must realize the indicated cycle groups and reduction. -/
structure Intersection (d : Pair) where
  S : Type
  [ring : CommRing S]
  I : SplitSq.Incidence
  integral : S ≃+ CH d.splitV 0
  mod2 : I.V ≃+ CH d.splitV 2
  red : S →+* I.V
  natural : ∀ x, mod2 (red x) = reduce 2 (integral x)
  c : S
  e : S
  cClass : red c = I.c
  eClass : red e = I.e 5
  flags : SplitSq.Comparison c e

attribute [instance] Intersection.ring

namespace Intersection
variable {d : Pair} (a : Intersection d)

theorem ker2 (x : a.S) : a.red x = 0 ↔ ∃ y, x = 2*y := by
  rw [← a.mod2.injective.eq_iff, map_zero, a.natural, reduce_exact]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨a.integral.symm z, a.integral.injective ?_⟩
    rw [two_mul, map_add, AddEquiv.apply_symm_apply, hz]
    rw [show (2:ℤ) = ((2:ℕ):ℤ) by decide, natCast_zsmul, two_smul]
  · rintro ⟨y,rfl⟩
    exact ⟨a.integral y, by rw [two_mul, map_add]; rw [show (2:ℤ) = ((2:ℕ):ℤ) by decide, natCast_zsmul, two_smul]⟩

theorem onto : Function.Surjective a.red := by
  intro c
  obtain ⟨z,hz⟩ := reduce_surjective 2 (a.mod2 c)
  refine ⟨a.integral.symm z, a.mod2.injective ?_⟩
  rw [a.natural, AddEquiv.apply_symm_apply, hz]

def realization (sq : ℕ → a.S → a.S)
    (compat : ∀ k x, a.red (sq k x) = a.I.sq k (a.red x)) :
    SplitSq.Realization a.c a.e sq where
  I := a.I
  red := a.red
  ker x := (a.ker2 x).mp
  cClass := a.cClass
  eClass := a.eClass
  compatibility := compat
  flags := a.flags
end Intersection

structure Last where
  d : Pair
  a : Intersection d
  lift : d.G → a.S
  res : d.U →+ a.S
  sq : ℕ → a.S → a.S
  compat : ∀ k x, a.red (sq k x) = a.I.sq k (a.red x)
  coeff : d.P → ℕ → a.S
  constantTerm : ∀ t, coeff t 0 = lift (d.generic t)
  b : d.P → ZMod 2
  beta : d.P → ZMod 2
  cliffordPartner : Prop
  support : cliffordPartner → ∀ t, ∃ T : Support, T.b = b t ∧ T.beta = beta t
  formulas : ∀ t, b t = 0 → beta t = 0 →
    ∃ D : SectionData d.U a.S, D.res = res ∧ D.sq = sq ∧ D.a = coeff t
  maximal : Submaximal.Test 4 4
  pullback : ∀ t, ∃ T : Finset Index, (∀ p ∈ T, Submaximal.valid 4 p) ∧
    (∀ p ∈ T, p.1 + ∑ j ∈ p.2, j = 6) ∧ maximal.rationalPull T ∧
    a.red (res t) = ∑ p ∈ T, a.I.c ^ p.1 * ∏ j ∈ p.2, a.I.e j

theorem Last.lemma4 (D : Last) (t : D.d.U) :
    D.a.I.permitted (D.a.red (D.res t)) := by
  obtain ⟨T,hv,hd,hr,he⟩ := D.pullback t
  exact ⟨T,hd,D.maximal.restrict T hv hr,he⟩

def Last.data (D : Last) : SplitSq.Data where
  U := D.d.U
  S := D.a.S
  P := D.d.P
  G := D.d.G
  generic := D.d.generic
  onto := D.d.onto
  lift := D.lift
  e := D.a.e
  c := D.a.c
  res := D.res
  sq := D.sq
  a := D.coeff
  constantTerm := D.constantTerm
  b := D.b
  beta := D.beta
  cliffordPartner := D.cliffordPartner
  support := D.support
  formulas := D.formulas
  geom := D.a.realization D.sq D.compat
  lemma4 := D.lemma4

theorem Last.exclude (D : Last) (h : D.cliffordPartner) :
    ¬ ∃ x : D.d.G, D.lift x = D.a.e := D.data.exclude h

structure Flags where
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
  maximal : Submaximal.Test 4 (s 4)
  rationalPull : ∀ j, 2 ≤ j → j ≤ 5 → special 3 j → maximal.rationalPull {(0,{j})}
  last : Last
  /-- 指数低下時にのみ必要になる Clifford 代数の比較。 -/
  comparison : s 3 = 4 → s 4 < 4 → last.cliffordPartner
  /-- 最後の段の有理性は、分裂後の像が e₅ になる類の存在を意味する。 -/
  realize : special 3 5 → ∃ x : last.d.G, last.lift x = last.a.e

theorem Flags.specialBound (d : Flags) (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 5)
    (hs : d.special 3 j) : d.s 4 + 2 ≤ j := by
  have hv : ∀ p ∈ ({(0,{j})} : Finset Index), Submaximal.valid 4 p := by
    simp [Submaximal.valid, Submaximal.len, lo, hi]
  have h := d.maximal.restrict _ hv (d.rationalPull j lo hi hs) (0,{j}) (by simp)
  exact h j (by simp)

def Flags.toFlags (d : Flags) : TwoFlags where
  rationalE5 := d.rationalE5
  K := d.K
  q := d.q
  s := d.s
  initial := d.initial
  Kstart := d.Kstart
  Kstep := d.Kstep
  qStep := d.qStep
  qDegree := d.qDegree
  sStart := d.sStart
  sStep := d.sStep
  special := d.special
  baseChange := d.baseChange
  restrictLine := d.restrictLine
  specialBound := d.specialBound
  last := d.last.data.toLastStep
  comparison := d.comparison
  realize := d.realize

theorem Flags.exclude (d : Flags) : ¬ d.rationalE5 := d.toFlags.exclude

end H4.Geometry
end
end

/-! ## LiftBasis -/
section
/-!
# §7.1 の基底の持ち上げと §8.2 の特殊類の係数

M は分裂後の全コホモロジー群、C は法 8 の Chow 群、ι は有限の基底添字集合。
対基底との交点数を並べる線形写像を用い、法 v で単位行列となる対の行列が
R 上で可逆であることを示す。基底の持ち上げ自体に次数の仮定は不要。
-/

namespace H4
open Module
noncomputable section

/-- 幾何学的入力は特殊化、Chow 基底とその持ち上げ、双対類との交点数。
行列の可逆性や持ち上げた族の一次独立性は仮定しない。 -/
structure LiftBasis (ι M C : Type*) [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module R M] [AddCommGroup C] [Module Z8 C] where
  red : M →+ C
  scalars : ∀ r x, red (r • x) = R.aug r • red x
  ker : ∀ x, red x = 0 → ∃ y, x = R.v • y
  chow : Basis ι Z8 C
  e : ι → M
  lift : ∀ i, red (e i) = chow i
  pair : M →ₗ[R] (ι → R)
  dual : ∀ i j, R.aug (pair (e i) j) = if i = j then 1 else 0

namespace LiftBasis
variable {ι M C : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module R M] [AddCommGroup C] [Module Z8 C]
  (d : LiftBasis ι M C)

/-- 係数ベクトルを持ち上げた族の一次結合に送る。 -/
def synth : (ι → R) →ₗ[R] M where
  toFun a := ∑ i, a i • d.e i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, mul_smul]

theorem synth_apply (a : ι → R) : d.synth a = ∑ i, a i • d.e i := rfl

theorem red_synth (a : ι → R) :
    d.red (d.synth a) = ∑ i, R.aug (a i) • d.chow i := by
  simp only [synth_apply, map_sum, d.scalars, d.lift]

theorem generate : Function.Surjective d.synth := by
  let l : Generic.Lift _ _ d.synth.toAddMonoidHom := {
    vS := (LinearMap.lsmul R (ι → R) R.v).toAddMonoidHom
    vT := (LinearMap.lsmul R M R.v).toAddMonoidHom
    comm := fun a => map_smul d.synth R.v a
    nil := by
      intro y
      change R.v • (R.v • (R.v • y)) = 0
      rw [← mul_smul, ← mul_smul, ← sq, ← pow_succ, R.cube, zero_smul]
    modV := by
      intro y
      let a : ι → R := fun i => R.constants (d.chow.equivFun (d.red y) i)
      have hy : d.red (d.synth a) = d.red y := by
        rw [d.red_synth]
        exact d.chow.sum_equivFun (d.red y)
      obtain ⟨z, hz⟩ := d.ker (y - d.synth a) (by rw [map_sub, hy, sub_self])
      exact ⟨a, z, by change y = d.synth a + R.v • z; rw [← hz, add_sub_cancel]⟩ }
  exact l.surj

/-- 双対類で測った値を並べる。列 i の成分 j は ⟨eᵢ,fⱼ⟩。 -/
def gram : Module.End R (ι → R) := d.pair.comp d.synth

theorem gram_mod (a : ι → R) (j : ι) : R.aug (d.gram a j) = R.aug (a j) := by
  change R.aug (d.pair (d.synth a) j) = _
  simp only [synth_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, d.dual]
  simp

/-- 対の行列から単位行列を引いた作用素の像は v の倍数。 -/
theorem error_factor (a : ι → R) : ∃ b, (d.gram - 1 : Module.End R (ι → R)) a = R.v • b := by
  have h (i : ι) : R.v ∣ d.gram a i - a i :=
    (R.aug_exact _).mp (by rw [map_sub, d.gram_mod, sub_self])
  choose b hb using h
  exact ⟨b, funext hb⟩

theorem error_cube : (d.gram - 1) ^ 3 = 0 := by
  let N := d.gram - 1
  change N ^ 3 = 0
  apply LinearMap.ext
  intro a
  obtain ⟨b, hb⟩ := d.error_factor a
  obtain ⟨c, hc⟩ := d.error_factor b
  obtain ⟨e, he⟩ := d.error_factor c
  change N a = R.v • b at hb
  change N b = R.v • c at hc
  change N c = R.v • e at he
  rw [pow_succ, sq, Module.End.mul_apply, Module.End.mul_apply, hb, map_smul, hc,
    map_smul, map_smul, he, ← mul_smul, ← mul_smul, ← sq, ← pow_succ, R.cube, zero_smul]
  rfl

theorem gram_unit : IsUnit d.gram := by
  have h : IsNilpotent (d.gram - 1) := ⟨3, d.error_cube⟩
  simpa only [add_sub_cancel] using h.isUnit_one_add

theorem independent : Function.Injective d.synth := by
  intro a b h
  apply ((Module.End.isUnit_iff d.gram).mp d.gram_unit).injective
  exact congrArg d.pair h

/-- 持ち上げられた族を mathlib の基底として構成する。 -/
def basis : Basis ι R M :=
  Basis.ofEquivFun (LinearEquiv.ofBijective d.synth ⟨d.independent, d.generate⟩).symm

theorem basis_apply (i : ι) : d.basis i = d.e i := by
  rw [basis, Basis.coe_ofEquivFun]
  change d.synth (Pi.single i 1) = d.e i
  simp [synth_apply, Pi.single_apply]

theorem synth_coords (x : M) : d.synth (d.basis.equivFun x) = x := by
  rw [synth_apply]
  simpa only [d.basis_apply] using d.basis.sum_equivFun x

/-- 各係数を法 v で還元したものが Chow 座標になる。 -/
theorem coordinates (x : M) (i : ι) :
    R.aug (d.basis.equivFun x i) = d.chow.equivFun (d.red x) i := by
  have h := d.red_synth (d.basis.equivFun x)
  rw [d.synth_coords, ← d.chow.equivFun_symm_apply] at h
  exact (congrFun (show d.chow.equivFun (d.red x) = fun j => R.aug (d.basis.equivFun x j) by
    rw [h, LinearEquiv.apply_symm_apply]) i).symm

/-- 次数 5 の成分への射影で固定される Chow 類では、他の次数の係数は零。 -/
theorem outside (deg : ι → ℕ) (π : C →ₗ[Z8] C)
    (onBasis : ∀ i, π (d.chow i) = if deg i = 5 then d.chow i else 0)
    (x : C) (hx : π x = x) (i : ι) (hi : deg i ≠ 5) :
    d.chow.equivFun x i = 0 := by
  conv_lhs => rw [← hx, ← d.chow.sum_equivFun x]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [onBasis]
  split
  · next hj =>
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [hji]
  · simp

/-- S は単独の特殊類 Eᵢ の添字全体、k は E₅ の添字。
法 (2,v) の還元で係数の和から e₅ の係数のみが残る。 -/
theorem e5 (deg : ι → ℕ) (π : C →ₗ[Z8] C)
    (onBasis : ∀ i, π (d.chow i) = if deg i = 5 then d.chow i else 0)
    (S : Finset ι) (k : ι) (hk : k ∈ S) (unique : ∀ i ∈ S, deg i = 5 → i = k)
    (x : M) (hx : π (d.red x) = d.red x) :
    R.modTwo (∑ i ∈ S, d.basis.equivFun x i) =
      bit (down (d.chow.equivFun (d.red x) k)) := by
  change bit (down (R.aug (∑ i ∈ S, d.basis.equivFun x i))) = _
  rw [map_sum, Finset.sum_eq_single_of_mem k hk, d.coordinates]
  intro i hi hne
  rw [d.coordinates]
  exact d.outside deg π onBasis _ hx i (fun h => hne (unique i hi h))

end LiftBasis

section Intersection

variable {ι A B : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra Z8 B]

/-- Chow 基底の双対類を選び、その持ち上げとの積の次数で線形写像を作る。
双対類の持ち上げは特殊化の全射性から選ぶ。 -/
def LiftBasis.ofIntersection (red : A →+* B)
    (onto : Function.Surjective red)
    (scalars : ∀ r x, red (r • x) = R.aug r • red x)
    (ker : ∀ x, red x = 0 → ∃ y, x = R.v • y)
    (chow : Basis ι Z8 B) (e : ι → A) (lift : ∀ i, red (e i) = chow i)
    (degree : A →ₗ[R] R) (degreeChow : B →ₗ[Z8] Z8)
    (compat : ∀ x, R.aug (degree x) = degreeChow (red x))
    (dual : ι → B)
    (pairing : ∀ i j, degreeChow (chow i * dual j) = if i = j then 1 else 0) :
    LiftBasis ι A B := by
  let f : ι → A := fun j => (onto (dual j)).choose
  have hf (j : ι) : red (f j) = dual j := (onto (dual j)).choose_spec
  refine {
    red := red.toAddMonoidHom
    scalars := scalars
    ker := ker
    chow := chow
    e := e
    lift := lift
    pair := LinearMap.pi fun j => degree.comp (LinearMap.mulRight R (f j))
    dual := ?_ }
  intro i j
  change R.aug (degree (e i * f j)) = _
  rw [compat, map_mul, lift, hf, pairing]

end Intersection

section Flag

/-- R の作用は分裂後の係数準同型による。 -/
local instance theoryModule (A : Theory) : Module R A := A.coeff.toModule

variable {s : Split} {ι C : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup C] [Module Z8 C]

/-- 単独の特殊類の係数和は v 倍と両立するので、R 線形である。 -/
theorem Split.single_scalar (s : Split) (r : R) (x : s.A) :
    s.single (r • x) = r * s.single x := by
  change s.single (s.A.coeff r * x) = _
  rw [R.expansion r]
  simp only [map_add, map_nsmul, map_one, map_pow, add_mul, smul_mul_assoc, one_mul]
  rw [show s.A.coeff R.v = s.A.v from rfl, s.single_v, s.single_v_sq]

theorem Split.single_of_basis (s : Split) (d : LiftBasis ι s.A C)
    (S : Finset ι) (onCell : ∀ i, s.single (d.e i) = if i ∈ S then 1 else 0)
    (x : s.A) : s.single x = ∑ i ∈ S, d.basis.equivFun x i := by
  conv_lhs => rw [← d.synth_coords x, d.synth_apply]
  simp only [map_sum, s.single_scalar, onCell, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- §8.2 B で求められる座標比較を、基底の表示と Chow 群上の次数射影から導く。 -/
def Stage.flagOfBasis (L : Stage s) (d : LiftBasis ι s.A C)
    (deg : ι → ℕ) (π : C →ₗ[Z8] C)
    (onBasis : ∀ i, π (d.chow i) = if deg i = 5 then d.chow i else 0)
    (S : Finset ι) (k : ι) (hk : k ∈ S) (unique : ∀ i ∈ S, deg i = 5 → i = k)
    (onCell : ∀ i, s.single (d.e i) = if i ∈ S then 1 else 0)
    (graded : ∀ x ∈ L.degree 5, π (d.red (L.res x)) = d.red (L.res x))
    (flags : Steenrod.TwoFlags) (height : L.height = flags.K 4)
    (coords : Steenrod.Coordinates flags ↥(L.degree 5))
    (chowE : ∀ x : L.degree 5, coords.e5 x =
      bit (down (d.chow.equivFun (d.red (L.res x.val)) k))) : L.FlagInput where
  flags := flags
  heightEq := height
  coords := coords
  compatible x := by
    change R.modTwo (s.single (L.res x.val)) = _
    rw [s.single_of_basis d S onCell, chowE]
    exact d.e5 deg π onBasis S k hk unique _ (graded x.val x.property)

end Flag

end
end H4

namespace H4.CoeffBase
open TensorProduct Module
noncomputable section

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (b : CoeffBase) {O : Type} [CommRing O] [Algebra b.Λ O]

/-- 構造射による押し出し p を係数変更して得られる次数写像。 -/
def degreeOver (p : O →ₗ[b.Λ] b.Λ) (S : Type) [CommRing S] [Algebra b.Λ S] :
    (O ⊗[b.Λ] S) →ₗ[S] S where
  toFun x := TensorProduct.lid b.Λ S (p.rTensor S x)
  map_add' x y := by simp
  map_smul' r x := by
    change TensorProduct.lid b.Λ S (p.rTensor S (((1 : O) ⊗ₜ[b.Λ] r) * x)) =
      r * TensorProduct.lid b.Λ S (p.rTensor S x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, map_add, map_add, mul_add]
    | tmul x s =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
        Algebra.smul_def, Algebra.smul_def]
      ring

theorem degree_change (p : O →ₗ[b.Λ] b.Λ) (x : O ⊗[b.Λ] R) :
    R.aug (b.degreeOver p R x) = b.degreeOver p Z8 (b.reduction O x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a r =>
    change R.aug (TensorProduct.lid b.Λ R (p.rTensor R (a ⊗ₜ[b.Λ] r))) =
      TensorProduct.lid b.Λ Z8 (p.rTensor Z8 (a ⊗ₜ[b.Λ] R.aug r))
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl

/-- 係数変更後の理論では、特殊化全射・核の記述・次数の両立性を証明済みの
テンソル積の補題から得る。残る入力は Chow 群での基底、双対類と持ち上げ。 -/
def liftFromChow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : O →ₗ[b.Λ] b.Λ) (chow : Basis ι Z8 (O ⊗[b.Λ] Z8))
    (e : ι → O ⊗[b.Λ] R) (lift : ∀ i, b.reduction O (e i) = chow i)
    (dual : ι → O ⊗[b.Λ] Z8)
    (pairing : ∀ i j, b.degreeOver p Z8 (chow i * dual j) = if i = j then 1 else 0) :
    LiftBasis ι (O ⊗[b.Λ] R) (O ⊗[b.Λ] Z8) := by
  refine LiftBasis.ofIntersection (b.reduction O).toRingHom (b.onto O) ?_
    (fun x => (b.exact O x).mp) chow e lift (b.degreeOver p R) (b.degreeOver p Z8)
    (b.degree_change p) dual pairing
  intro r x
  change b.reduction O (((1 : O) ⊗ₜ[b.Λ] r) * x) =
    ((1 : O) ⊗ₜ[b.Λ] R.aug r) * b.reduction O x
  rw [map_mul]
  rfl

end
end H4.CoeffBase
end

/-! ## Refined -/
section
/-!
# 15 変数の場合の命題9と各幾何学的入力

補題3・4の次数による制約を3か所で用いる。式 (8)、(9)、(10) のいずれも
入力に含まない。実際の二次形式からこれらのデータを構成する問題は残る。
-/
noncomputable section
namespace H4.Geometry

open Steenrod (Index special5 power5)
variable {s : H4.Split} {F L K : Stage s}

/-- Chow 座標のうち、係数が非零の単項式の引き戻しを調べる。 -/
structure RationalClasses (K : Stage s) (d : Flags) where
  A : Type
  [groupA : AddCommGroup A]
  rational : AddSubgroup A
  basis : Index → A
  indices : Finset Index
  valid : ∀ p ∈ indices, Submaximal.valid 7 p
  hasE5 : special5 ∈ indices
  degree : ∀ p ∈ indices, p.1 + ∑ j ∈ p.2, j = 5
  coeff : ↥(K.degree 5) → Index → ZMod 2
  expansion : ∀ x, (∑ p ∈ indices, if coeff x p = 0 then 0 else basis p) ∈ rational
  maximal : Submaximal.Test 7 (d.K 4)
  pull : ∀ x, maximal.rationalPull (indices.filter fun p => coeff x p ≠ 0)
  rationalPower : basis power5 ∈ rational
  identify : basis special5 ∈ rational → d.rationalE5

attribute [instance] RationalClasses.groupA

def RationalClasses.coords {d : Flags} (a : RationalClasses K d) :
    Steenrod.Coordinates d.toFlags ↥(K.degree 5) where
  A := a.A
  rational := a.rational
  basis := a.basis
  indices := a.indices
  hasE5 := a.hasE5
  degree := a.degree
  coeff := a.coeff
  expansion := a.expansion
  allowed x p hp hn := a.maximal.restrict _
    (fun q hq => a.valid q (Finset.mem_filter.mp hq).1) (a.pull x) p (Finset.mem_filter.mpr ⟨hp,hn⟩)
  rationalPower := a.rationalPower
  identify := a.identify

local instance scalar (A : Theory) : Module R A := A.coeff.toModule

/-- The degree-5 Chow coordinate is extracted after reducing the integral basis.
    The R-coordinate of a nontrivial lift is not part of the input. -/
structure BasisData (K : Stage s) (d : Flags) where
  C : Type
  [groupC : AddCommGroup C]
  [moduleC : Module Z8 C]
  ι : Type
  [fin : Fintype ι]
  [deq : DecidableEq ι]
  basis : LiftBasis ι s.A C
  deg : ι → ℕ
  π : C →ₗ[Z8] C
  onBasis : ∀ i, π (basis.chow i) = if deg i = 5 then basis.chow i else 0
  single : Finset ι
  k : ι
  mem : k ∈ single
  unique : ∀ i ∈ single, deg i = 5 → i = k
  onCell : ∀ i, s.single (basis.e i) = if i ∈ single then 1 else 0
  graded : ∀ x ∈ K.degree 5, π (basis.red (K.res x)) = basis.red (K.res x)
  classes : RationalClasses K d
  chowE : ∀ x : K.degree 5, classes.coeff x special5 =
    bit (down (basis.chow.equivFun (basis.red (K.res x.val)) k))

attribute [instance] BasisData.groupC BasisData.moduleC BasisData.fin BasisData.deq

def BasisData.flag {d : Flags} (a : BasisData K d) (h : K.height = d.K 4) : K.FlagInput :=
  K.flagOfBasis a.basis a.deg a.π a.onBasis a.single a.k a.mem a.unique a.onCell a.graded
    d.toFlags h a.classes.coords a.chowE

/-- Geometric hypotheses still to be supplied at one function field extension. -/
structure Extension (F L : Stage s) where
  K : Stage s
  generic : Lazard.base.Graded L
  flag : Lazard.base.Graded K
  integralL : IntegralData generic
  integralK : IntegralData flag
  indices : F.I → Flags
  start : ∀ h, (indices h).K 0 = F.height
  first : ∀ h, (indices h).K 1 = L.height
  fourth : ∀ h, (indices h).K 4 = K.height
  coordinates : ∀ h, BasisData K (indices h)
  product : Product F L K generic

namespace Extension
variable (d : Extension F L)

def step : Step F L where
  K := d.K
  onFlag := d.flag.reduction d.integralK.lemma7
  onGeneric := d.generic.reduction d.integralL.lemma7
  flagData hi := (d.coordinates hi).flag (d.fourth hi).symm
  first := d.start
  next := d.first
  projection := d.product.projection

theorem eq9 (hi : F.I) (u : d.K.A) (hu : u ∈ d.K.degree 2) :
    down (s.lambda8 (d.K.res u)) = 0 :=
  d.K.eq9 (d.flag.reduction d.integralK.lemma7) (d.step.flagData hi) u hu

include d in
theorem proposition9 (hi : F.I) (h : F.H) : L.I ∧ L.H :=
  d.step.proposition9 hi h

end Extension
end H4.Geometry
end
end
