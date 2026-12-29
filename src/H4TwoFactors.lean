import H4TwoLeibniz
import H4TwoSmall

/-! # 一因子の比較から TwoTests と FiveTest を同時に導く -/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Work.T10 H4.Work.T10.Family
open H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Stacks433.A3 H4.Stacks433.B
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Work.T05.Weight
open H4.Work.T09 H4.Work.T17 H4.CommonField H4.CommonField.Eighth
open H4.CommonField.Eighth.Sweeps H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

local notation "π₀" => IAS.genericMap Gr.π
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber :=
  H4.Generic.Cycles.Diagonal.noeth (IAS.genericMap Gr.π)

variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} {U : ℕ → AddMonoid.End G}

variable {R : Type*} [CommRing R] (a : Operators fiberTerms Q)

/-- 恒等射の補正項が消えるので、空積の通常成分だけで初期値が決まる。 -/
theorem coordinates_unit (qp : H4.LM.QuasiProjective π₀)
    (j : CH (Target τ) 8 →+ R) (xs : List R)
    (words : ∀ l : List ℕ, l.sum + l.length ≤ 8 →
      readGr j (listWord U l) = wordValue (rootClasses xs) l) :
    coordinates j (lifted a qp []) = (1,0,0) := by
  have w := words [] (by decide)
  have h := (lifted_mem a qp [] 0 (by decide) (by decide)).2
  change pullSmall j (reduce 8 (Gr.restrictCH (prime 0 (genericPoint Gr.scheme)))) = (1 : R) at w
  rw [Gr.restrict_unit] at w
  change (pullSmall j (lifted a qp []).1, pullSmall j (lifted a qp []).2.1,
    pullSmall j (lifted a qp []).2.2) = _
  rw [h,unit_zero]
  exact Prod.ext w (Prod.ext (map_zero _) (map_zero _))

theorem tests_of_factors (s : Sweeps.Step U S) (even : EvenReads S.moments.tests)
    (r : Resolution π₀) (short : ShortTest fiberTerms r 2) (f : ModTwo fiberTerms r 5)
    (res : RestrictsTwo U)
    (first : FirstOnUnit a) (move : Slide a)
    (j : CH (Target τ) 8 →+ R) (inj : Function.Injective j) (xs : List R)
    (words : ∀ l : List ℕ, l.sum + l.length ≤ 8 →
      readGr j (listWord U l) = wordValue (rootClasses xs) l)
    (h8 : (8 : R) = 0) (c : R) (e u : ℕ → R) (w : Seed.Whitney c e u)
    (hc : rootClasses xs 1 = c)
    (high : ∀ i, 3 ≤ i → i ≤ 8 → rootClasses xs i = 2 * e i)
    (one : SmallStep a j 1 (c,c^4,4*c^7))
    (two : SmallStep a j 2 (rootClasses xs 2,rootPairs firstPair xs,rootPairs pairCoeff xs)) :
    TwoTests (readTests _ even) baseTerms ∧ FiveTest (readTests _ even) baseTerms := by
  obtain ⟨q,sq⟩ := small_matches a IAS.model_qp j inj xs words h8 c e u w hc high
    (coordinates_unit a IAS.model_qp j xs words) one two
  exact twoTests s even r short f
    (five_of_factors a IAS.model_qp s even r f res first move) q sq

open H4.Work.T05.OnFiber H4.Work.FlagProbe.Plane H4.Work.T09.Direct
attribute [local instance] integral_model model_noetherian

/-- Gr 上の移動と制限の比較を、ともに同じ余次元の素サイクルで調べる。 -/
private theorem compare_on_degree {A : Type*} [AddCommGroup A] (f g : G →+ A)
    {n : ℕ} {x : G} (hx : x ∈ degree Gr.scheme 0 n)
    (h : ∀ y : Gr.scheme, Order.coheight y = n → f (prime 0 y) = g (prime 0 y)) :
    f x = g x := by
  obtain ⟨z,hz,rfl⟩ := hx
  apply sub_eq_zero.mp
  change cl 0 z ∈ (f - g).ker
  apply Low.of_primes
  intro y hy
  exact sub_eq_zero.mpr (h y (hz y hy))

theorem RestrictsTwo.of_primes
    (h : ∀ n i : ℕ, 0 < i → n+i ≤ 8 → ∀ y : Gr.scheme, Order.coheight y = n →
      reduce 2 (Gr.restrictCH (shift grGrading U i (prime 0 y))) =
        reduce 2 (Q i (Gr.restrictCH (prime 0 y)))) : RestrictsTwo U := by
  intro n i hi bound x hx
  exact compare_on_degree ((reduce 2).comp (Gr.restrictCH.comp (shift grGrading U i)))
    ((reduce 2).comp ((Q i).comp Gr.restrictCH)) hx (h n i hi bound)

/-- 源の計算に使う二つの比較を、三行の偶性にも使う。
一般ファイバーの各語を同じ余次元で通常の Gr に持ち上げてから、
一因子の比較を適用する。第 8 冪の消滅や一次作用の正規化は不要。 -/
theorem wordStep_of_restriction (s : Sweeps.Step U S) (res : RestrictsTwo U) :
    WordStep Q (fromGeneric τ 0) S := by
  intro b c h B n p bound x hx
  have deg : x ∈ degree Gr.fiber 0 n :=
    word_degree (fun i _ _ => shift_mem uniform Projective.sixChern i) hx
  obtain ⟨v,hv,rfl⟩ := Gr.restrict_onto n deg
  let t := B.move.comp (specializeGr τ)
  let f := fiberC B.qp B.π B.line (p+1)
  have step : t (shift grGrading U (p+1) v) = f (t v) :=
    compare_on_degree (t.comp (shift grGrading U (p+1))) (f.comp t) hv (s b c h n p bound)
  exact (Parity.mod_map (B.move.comp (fromGeneric τ 0))
    (res n (p+1) (by omega) bound v hv)).symm.trans (congrArg (reduce 2) step)

theorem fifteen_of_factors (s : Sweeps.Step U S)
    (r : Resolution π₀) (short : ShortTest fiberTerms r 2) (f : ModTwo fiberTerms r 5)
    (res : RestrictsTwo U)
    (first : FirstOnUnit a) (move : Slide a)
    (j : CH (Target τ) 8 →+ R) (inj : Function.Injective j) (xs : List R)
    (words : ∀ l : List ℕ, l.sum + l.length ≤ 8 →
      readGr j (listWord U l) = wordValue (rootClasses xs) l)
    (h8 : (8 : R) = 0) (c : R) (e u : ℕ → R) (w : Seed.Whitney c e u)
    (hc : rootClasses xs 1 = c)
    (high : ∀ i, 3 ≤ i → i ≤ 8 → rootClasses xs i = 2 * e i)
    (one : SmallStep a j 1 (c,c^4,4*c^7))
    (two : SmallStep a j 2 (rootClasses xs 2,rootPairs firstPair xs,rootPairs pairCoeff xs))
    (pres : Preservation (@D5.terms @D5.allModels) S.moments.tests) :
    KaplanskyUInvariant.IsUInvariant 15 := by
  have step := wordStep_of_restriction s res
  obtain ⟨h₂,h₅⟩ := tests_of_factors a s (step.even_of_parity H4.Stacks433.Eighth.parity_six)
    r short f res first move j inj xs words h8 c e u w hc high one two
  exact H4.Stacks433.Eighth.fifteen step H4.Stacks433.Eighth.parity_six h₂ h₅ pres

#check fifteen_of_factors
#print axioms coordinates_unit
#print axioms tests_of_factors
#print axioms RestrictsTwo.of_primes
#print axioms wordStep_of_restriction
#print axioms fifteen_of_factors
end H4.Stacks433.Two
end
