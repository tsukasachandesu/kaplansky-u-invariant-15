import H4SeedMultiplication
import H4SeedHigh

/-!
# 初期体の補正 Chow 群 M² の加法的生成

作用素の補正項を固定し、実際に基本類へ作用させた積を使う。
二度の核公式と v² = 4t² によって 2, 5, 8 の三項に分ける。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
namespace H4.LM.Truncated
open Generic.Cycles Generic.Cycles.Product Generic.Cycles.Frame Generic.Cycles.Diagonal Corrected
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}
  {u : Terms p} {Q U : Op P}

/-- 正次数の補正成分。閉性の入力を滑らかなモデルに限定する。 -/
structure Operators (u : Terms p) (Q : Op P) where
  linear : ℕ → AddMonoid.End (CH P 8)
  quadratic : ℕ → AddMonoid.End (CH P 8)
  on_gen : ∀ i : ℕ, 0 < i → i ≤ 8 → ∀ W : Source p,
    0 ≤ Corrected.codim W → Corrected.codim W + i ≤ 14 →
    multiply (Q i) (linear i) (quadratic i) ((corrected u).gen W) ∈
      (corrected u).M (Corrected.codim W + i)

namespace Operators
variable [Smooth p] [QuasiCompact p] {qp : QuasiProjective p} {a : Operators u Q}

def op (a : Operators u Q) (i : ℕ) := multiply (Q i) (a.linear i) (a.quadratic i)

/-- 最後の添字は 2 以上の因子を含んでいることを表す命題。 -/
inductive Monomial (a : Operators u Q) (qp : QuasiProjective p) :
    ℕ → Carrier P → Prop → Prop
  | unit : Monomial a qp 0 ((corrected u).gen (baseSource qp)) False
  | mul {n x t} (i : ℕ) (hi : 0 < i) :
      Monomial a qp n x t → Monomial a qp (n+i) (a.op i x) (2 ≤ i ∨ t)

theorem Monomial.mem {n x t} (m : a.Monomial qp n x t) (hn : n ≤ 8) :
    x ∈ (corrected u).M n := by
  induction m with
  | unit => exact (baseSource_unit qp u).1
  | @mul n x t i hi w ih =>
    exact multiply_mem (n:=n) (i:=i) hn (a.on_gen i hi (by omega)) (ih (by omega))

theorem lift_word (a : Operators u Q) (qp : QuasiProjective p) {n z} (h : Word Q n z) :
    ∃ x t, a.Monomial qp n x t ∧ (reduction u).red x = reduce 8 z := by
  induction h with
  | unit => exact ⟨_,_,.unit,(baseSource_unit qp u).2⟩
  | mul i hi w ih =>
    obtain ⟨x,t,m,e⟩ := ih
    exact ⟨_,_,.mul i hi m,multiply_reduce e⟩

theorem lift_high (a : Operators u Q) (qp : QuasiProjective p) {n z} (h : Higher Q n z) :
    ∃ x t, a.Monomial qp n x t ∧ t ∧ (reduction u).red x = reduce 8 z := by
  induction h with
  | hit i hi w =>
    obtain ⟨x,t,m,e⟩ := a.lift_word qp w
    exact ⟨_,_,.mul i (by omega) m,.inl hi,multiply_reduce e⟩
  | first w ih =>
    obtain ⟨x,t,m,ht,e⟩ := ih
    exact ⟨_,_,.mul 1 (by decide) m,.inr ht,multiply_reduce e⟩

/-- 8 次のときだけ、高次因子を含む積に限る。 -/
def products (a : Operators u Q) (qp : QuasiProjective p) (n : ℕ) :=
  AddSubgroup.closure {x | ∃ t, a.Monomial qp n x t ∧ (n = 8 → t)}

theorem products_mem {n : ℕ} (hn : n ≤ 8) :
    a.products qp n ≤ ((corrected u).M n).toAddSubgroup :=
  (AddSubgroup.closure_le _).mpr fun _ ⟨_,m,_⟩ => m.mem hn

theorem products_span {n : ℕ} (hn : n < 8)
    (h : chow P n ≤ (words Q n).map (reduce 8)) :
    chow P n ≤ (a.products qp n).map (reduction u).red := by
  refine h.trans (AddSubgroup.map_le_iff_le_comap.mpr ((AddSubgroup.closure_le _).mpr ?_))
  intro z hz
  obtain ⟨x,t,m,e⟩ := a.lift_word qp hz
  exact ⟨x,AddSubgroup.subset_closure ⟨t,m,fun h => (hn.ne h).elim⟩,e⟩

theorem high_span (h : chow P 8 ≤ (higher Q 8).map (reduce 8)) :
    chow P 8 ≤ (a.products qp 8).map (reduction u).red := by
  refine h.trans (AddSubgroup.map_le_iff_le_comap.mpr ((AddSubgroup.closure_le _).mpr ?_))
  intro z hz
  obtain ⟨x,t,m,ht,e⟩ := a.lift_high qp hz
  exact ⟨x,AddSubgroup.subset_closure ⟨t,m,fun _ => ht⟩,e⟩

variable {r : Resolution p}

/-- 原稿 §8.1 から還元の議論に渡す通常の生成は、この三次数に限る。 -/
abbrev InitialSpan (Q : Op P) : Prop :=
  chow P 2 ≤ (words Q 2).map (reduce 8) ∧
  chow P 5 ≤ (words Q 5).map (reduce 8) ∧
  chow P 8 ≤ (words Q 8).map (reduce 8)

/-- 補正群の任意の元について x = y₂ + v y₅ + v² y₈。
    分裂写像も係数検出も使わない。 -/
theorem decompose (a : Operators u (quotientChern U)) (qp : QuasiProjective p)
    (h : InitialSpan (quotientChern U))
    (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    {x : Carrier P} (hx : x ∈ (corrected u).M 2) :
    ∃ y ∈ a.products qp 2, ∃ z ∈ a.products qp 5, ∃ w ∈ a.products qp 8,
      x = y + timesV P (z + timesV P w) := by
  obtain ⟨s₂,s₅,s₈⟩ := h
  have high := s₈.trans (AddSubgroup.map_mono (high_words U 8 (by decide)))
  let R := reduction u
  obtain ⟨y,hy,ey⟩ := products_span (a:=a) (qp:=qp) (n:=2) (by decide) s₂ (R.red_mem _ hx)
  obtain ⟨b,hb⟩ := h₂.difference R hx (products_mem (by decide) hy) ey.symm
  obtain ⟨z,hz,ez⟩ := products_span (a:=a) (qp:=qp) (n:=5) (by decide) s₅ (R.red_mem _ b.property)
  obtain ⟨c,hc⟩ := h₅.difference R b.property (products_mem (by decide) hz) ez.symm
  obtain ⟨w,hw,ew⟩ := high_span (a:=a) (qp:=qp) high (R.red_mem _ c.property)
  refine ⟨y,hy,z,hz,w,hw,?_⟩
  change w.1 = c.val.1 at ew
  change x = y + timesV P b.val at hb
  change b.val = z + timesV P c.val at hc
  rw [hb,hc,map_add,map_add,square,square,ew]

#print axioms decompose
end Operators
end H4.LM.Truncated
end
