import H4TwoOperators

/-! # 余次元 2 までの一因子の作用から二つの比較を同時に得る

Q₂ は単位に一回、c² は単位と余次元 1 の類に順に作用させる。
法 8 の三成分を比較するのに必要な通常の素サイクルの余次元だけを取り出す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Work.T10 H4.Work.T10.Family
open H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Stacks433.A3 H4.Stacks433.B
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Work.T05.Weight
open H4.Work.T09 H4.Work.T17 H4.CommonField H4.CommonField.Eighth
open H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

local notation "π₀" => IAS.genericMap Gr.π
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber :=
  H4.Generic.Cycles.Diagonal.noeth (IAS.genericMap Gr.π)

variable {τ : Symmetric.F →+* ℂ} {R : Type*} [CommRing R]
    {U : ℕ → AddMonoid.End G}
    (a : Operators fiberTerms Q) (qp : H4.LM.QuasiProjective π₀)

/-- t³ = 0 における二つの補正類の積。 -/
def convolution (x y : R × R × R) : R × R × R :=
  (x.1*y.1, x.1*y.2.1+x.2.1*y.1, x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1)

/-- 入力次数と作用の次数の和が 2 以下のときだけ比較する。 -/
def SmallStep (j : CH (Target τ) 8 →+ R) (i : ℕ) (x : R × R × R) : Prop :=
  ∀ n : ℕ, n+i ≤ 2 → ∀ y ∈ fiberGroup.M (n : ℤ),
    coordinates j (a.op i y) = convolution x (coordinates j y)

private theorem convolution_unit (x : R × R × R) :
    convolution x (1,0,0) = x := by
  simp [convolution]

private theorem convolution_square (h8 : (8 : R) = 0) (c : R) :
    convolution (c,c^4,4*c^7) (c,c^4,4*c^7) = (c^2,firstPair c c,c^8) := by
  rw [← pairCoeff_self h8 c]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [convolution,firstPair,pairCoeff] <;> ring

/-- 一因子作用を三回だけ使い、二つの積の補正三成分を求める。 -/
theorem coordinates_small (j : CH (Target τ) 8 →+ R) (xs : List R)
    (h8 : (8 : R) = 0) (c : R)
    (unit : coordinates j (lifted a qp []) = (1,0,0))
    (one : SmallStep a j 1 (c,c^4,4*c^7))
    (two : SmallStep a j 2 (rootClasses xs 2,rootPairs firstPair xs,rootPairs pairCoeff xs)) :
    coordinates j (lifted a qp [2]) =
      (rootClasses xs 2,rootPairs firstPair xs,rootPairs pairCoeff xs) ∧
    coordinates j (lifted a qp [1,1]) = (c^2,firstPair c c,c^8) := by
  have m := (lifted_mem a qp [] 0 (by decide) (by decide)).1
  have n := (lifted_mem a qp [1] 1 (by decide) (by decide)).1
  have e₁ := one 0 (by decide) (lifted a qp []) m
  rw [unit,convolution_unit] at e₁
  have f : coordinates j (lifted a qp [1]) = (c,c^4,4*c^7) := e₁
  constructor
  · have e₂ := two 0 (by decide) (lifted a qp []) m
    rw [unit,convolution_unit] at e₂
    exact e₂
  · have e₁₁ := one 1 (by decide) (lifted a qp [1]) n
    rw [f,convolution_square h8] at e₁₁
    exact e₁₁

theorem small_matches (j : CH (Target τ) 8 →+ R) (inj : Function.Injective j)
    (xs : List R)
    (words : ∀ l : List ℕ, l.sum + l.length ≤ 8 →
      readGr j (listWord U l) = wordValue (rootClasses xs) l)
    (h8 : (8 : R) = 0) (c : R) (e u : ℕ → R) (w : Seed.Whitney c e u)
    (hc : rootClasses xs 1 = c)
    (high : ∀ i, 3 ≤ i → i ≤ 8 → rootClasses xs i = 2 * e i)
    (unit : coordinates j (lifted a qp []) = (1,0,0))
    (one : SmallStep a j 1 (c,c^4,4*c^7))
    (two : SmallStep a j 2 (rootClasses xs 2,rootPairs firstPair xs,rootPairs pairCoeff xs)) :
    Matches τ q2 (classQ U) ∧ Matches τ q11 (classSquare U) := by
  obtain ⟨ha,ea⟩ := lifted_mem a qp [2] 2 (by decide) (by decide)
  obtain ⟨hb,eb⟩ := lifted_mem a qp [1,1] 2 (by decide) (by decide)
  obtain ⟨hq,hs⟩ := coordinates_roots j xs words h8 c e u w hc high
  obtain ⟨q,sq⟩ := coordinates_small a qp j xs h8 c unit one two
  exact ⟨⟨_,ha,ea,coordinates_inj inj (q.trans hq.symm)⟩,
    ⟨_,hb,eb,coordinates_inj inj (sq.trans hs.symm)⟩⟩

theorem small_linear_mem (d : ℤ) {y : Carrier Gr.fiber}
    (hy : y ∈ fiberGroup.M d) : y.2.1 ∈ chow Gr.fiber (d+3) := by
  let p : Carrier Gr.fiber →+ CH Gr.fiber 8 :=
    (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
  refine fiberGroup.M_le d ((chow Gr.fiber (d+3)).comap p) ?_ ?_ hy
  · intro W hw
    have h := (term_degrees D5.genericModels W).1
    rw [hw] at h
    exact h
  · rintro _ ⟨z,hz,rfl⟩
    exact (chow Gr.fiber (d+3)).zsmul_mem ((reduction fiberTerms).red_mem _ hz) (-2)

theorem small_quadratic_mem (d : ℤ) {y : Carrier Gr.fiber}
    (hy : y ∈ fiberGroup.M d) : y.2.2 ∈ chow Gr.fiber (d+6) := by
  let p : Carrier Gr.fiber →+ CH Gr.fiber 8 :=
    (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)
  refine fiberGroup.M_le d ((chow Gr.fiber (d+6)).comap p) ?_ ?_ hy
  · intro W hw
    have h := (term_degrees D5.genericModels W).2
    rw [hw] at h
    exact h
  · rintro _ ⟨z,hz,rfl⟩
    have h := small_linear_mem (d+3) hz
    rw [show d+3+3 = d+6 by omega] at h
    exact (chow Gr.fiber (d+6)).zsmul_mem h (-2)

/-- 法 8 の普通の Chow 群から共通模型を経由した一成分の読み取り。 -/
def pullSmall (j : CH (Target τ) 8 →+ R) : CH Gr.fiber 8 →+ R :=
  j.comp (fromGeneric τ 8)

/-- 通常の素サイクルに対して作用の一項を引き戻す。 -/
def OnPrime (j : CH (Target τ) 8 →+ R) (b : AddMonoid.End (CH Gr.fiber 8))
    (d : ℤ) (r : R) : Prop :=
  ∀ z : Gr.fiber, pointCodim z = d →
    pullSmall j (b (prime 8 z)) = r * pullSmall j (prime 8 z)

private theorem on_chow {j : CH (Target τ) 8 →+ R} {b : AddMonoid.End (CH Gr.fiber 8)}
    {d : ℤ} {r : R} (h : OnPrime j b d r) {z : CH Gr.fiber 8} (hz : z ∈ chow Gr.fiber d) :
    pullSmall j (b z) = r * pullSmall j z := by
  unfold chow at hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x,hx,rfl⟩ := hz
    exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,mul_add]
  | neg x _ hx => rw [map_neg,map_neg,hx,map_neg,mul_neg]

/-- n, n+3, n+6 の三次数で通常項、初めの二次数で一次項、
    n だけで二次項を調べれば足りる。 -/
theorem smallStep_of_primes (j : CH (Target τ) 8 →+ R) (i : ℕ) (x : R × R × R)
    (usual : ∀ n : ℕ, n+i ≤ 2 → ∀ k : ℕ, k ≤ 2 →
      OnPrime j (mod8End (Q i)) ((n : ℤ) + 3*k) x.1)
    (linear : ∀ n : ℕ, n+i ≤ 2 → ∀ k : ℕ, k ≤ 1 →
      OnPrime j (a.linear i) ((n : ℤ) + 3*k) x.2.1)
    (quadratic : ∀ n : ℕ, n+i ≤ 2 → OnPrime j (a.quadratic i) n x.2.2) :
    SmallStep a j i x := by
  intro n hn y hy
  have h₀ : y.1 ∈ chow Gr.fiber n := (reduction fiberTerms).red_mem _ hy
  have h₁ := small_linear_mem _ hy
  have h₂ := small_quadratic_mem _ hy
  have u₀ := usual n hn 0 (by decide)
  have u₁ := usual n hn 1 (by decide)
  have u₂ := usual n hn 2 (by decide)
  have l₀ := linear n hn 0 (by decide)
  have l₁ := linear n hn 1 (by decide)
  norm_num at u₀ u₁ u₂ l₀ l₁
  let t := pullSmall j
  let b := mod8End (Q i)
  change (t (b y.1),t (b y.2.1 + a.linear i y.1),
    t (b y.2.2 + a.linear i y.2.1 + a.quadratic i y.1)) =
    (x.1 * t y.1,x.1 * t y.2.1 + x.2.1 * t y.1,
      x.1 * t y.2.2 + x.2.1 * t y.2.1 + x.2.2 * t y.1)
  simp only [t,b,map_add,on_chow u₀ h₀,on_chow u₁ h₁,on_chow u₂ h₂,
    on_chow l₀ h₀,on_chow l₁ h₁,on_chow (quadratic n hn) h₀]

#print axioms small_matches
#print axioms smallStep_of_primes
end H4.Stacks433.Two
end
