import H4SurfaceMultiplicity

/-!
# 主因子と切断の交換を H4 の位数と長さだけで書く

余次元二の点ごとの等式。重複度にも枝上の交点数にも H4 の
colength を使う。residue field の拡大や有理係数は介さない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.LogModel
namespace H4.Work.T04.Surface
open OAI.AlgebraicGeometry.Divisors.LineBundles
open SurfaceRationalOrderIntersection.BundleCycles
open SurfaceIntersectionFormula.BundleCycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {y : X}

def weighted (b : LocalRing y) (n : ∀ x : X, x ⤳ y → ℤ) : ℤ := by
  classical
  exact ∑ P ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing (LocalRing y)
      (Ideal.span {b})).toFinset,
    if hp : P ∈ (Ideal.span {b}).minimalPrimes then
      let := hp.isPrime
      let x := (of_prime P).choose
      let h : x ⤳ y := (of_prime P).choose_spec.choose
      ((colength (genericPoint_specializes x) (germ h b)).toNat : ℤ) * n x h
    else 0

theorem weighted_as_sum (b : LocalRing y) (n : ∀ x : X, x ⤳ y → ℤ)
    (f : Ideal (LocalRing y) → ℤ)
    (e : ∀ (x : X) (h : x ⤳ y), vanishing h ∈ (Ideal.span {b}).minimalPrimes →
      ((colength (genericPoint_specializes x) (germ h b)).toNat : ℤ) * n x h =
        f (vanishing h)) :
    weighted b n = ∑ P ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing (LocalRing y)
      (Ideal.span {b})).toFinset, f P := by
  classical
  unfold weighted
  apply Finset.sum_congr rfl
  intro P hP
  have hp : P ∈ (Ideal.span {b}).minimalPrimes := by simpa only [Set.Finite.mem_toFinset] using hP
  rw [dif_pos hp]
  let := hp.isPrime
  have h := (of_prime P).choose_spec.choose
  have he : vanishing h = P := (of_prime P).choose_spec.choose_spec
  exact (e _ h (he.symm ▸ hp)).trans (congrArg f he)

theorem weighted_section (a b : LocalRing y) :
    weighted b (fun _ h => (colength h a).toNat) = surfaceIntersectionNumber a b := by
  apply weighted_as_sum
  intro x h hp
  rw [surfaceIntersectionSummand,dif_pos hp,multiplicity,primeIntersectionQuotientLength_eq_ord,
    ← colength_ord]

/-- n は各成分に制限した局所単元の位数。 -/
def Reads (g : (LocalRing (genericPoint X))ˣ) (b : LocalRing y) (n : ∀ x : X, x ⤳ y → ℤ) : Prop :=
  ∀ (x : X) (h : x ⤳ y), b ∈ vanishing h → y ⋖ x → x ⋖ genericPoint X →
    ∀ w : (LocalRing x)ˣ, atGeneric x w.val = g.val → HasOrder h w.val (n x h)

theorem exchange_h4 (hy : Order.coheight y = 2) {g : (LocalRing (genericPoint X))ˣ}
    {b : LocalRing y} (hb : b ≠ 0) (hu : ¬ IsUnit b) (avoid : Avoids g b) :
    ∃ a c : LocalRing y, atGeneric y a = g.val * atGeneric y c ∧ a ≠ 0 ∧ c ≠ 0 ∧
      ∀ n : ∀ x : X, x ⤳ y → ℤ, Reads g b n →
        weighted b n = weighted a (fun _ h => (colength h b).toNat) -
          weighted c (fun _ h => (colength h b).toNat) := by
  obtain ⟨a,c,e,ha,hc,orders,eq⟩ := local_exchange hy hb hu avoid
  refine ⟨a,c,e,ha,hc,fun n hn => ?_⟩
  rw [weighted_section,weighted_section,← eq]
  apply weighted_as_sum
  intro x h hp
  obtain ⟨mem,h1,h2⟩ := (minimal_iff hb hy h).mp hp
  obtain ⟨w,hw⟩ := avoid x h h2 mem
  have ord := order_unique h (hn x h mem h1 h2 w hw) (orders x h hp w hw)
  rw [surfaceRationalIntersectionSummand,dif_pos hp,multiplicity,ord]

#print axioms exchange_h4
end H4.Work.T04.Surface
end
