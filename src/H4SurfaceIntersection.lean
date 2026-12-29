import H4OpenAISurface
import H4SurfaceAvoid

/-!
# 主因子と一次切断の局所交点数の交換

切断 b の全ての素成分上で u/v が単元のときに限り、各成分への
制限を取る。R の正規性は不要。整数で等式を得た後で係数を落とせる。
-/
noncomputable section
namespace H4.Work.T04.Surface
open OAI.AlgebraicGeometry.Divisors.LineBundles
open SurfaceRationalOrderIntersection.BundleCycles
open SurfaceIntersectionFormula.BundleCycles
open SurfaceProperCriterion.BundleCycles

variable {R : Type*} [CommRing R] [IsDomain R]

theorem ratio {u v a c r s : R} (hv : v ≠ 0) (e : c * u = v * a) (f : s * u = v * r)
    (P : Ideal R) [P.IsPrime] (hc : c ∉ P) (hs : s ∉ P) :
    primeSupportRationalFunction a c P = primeSupportRationalFunction r s P := by
  have h : a * s = r * c := by
    apply mul_left_cancel₀ hv
    rw [← mul_assoc,← e,← mul_assoc v,← f]
    ring
  let q := (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mk P)
  have ne (x : R) (hx : x ∉ P) : q x ≠ 0 := by
    rw [show q = (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mk P) from rfl,
      RingHom.comp_apply,Ne,← map_zero (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))),
      (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  change q a / q c = q r / q s
  rw [div_eq_div_iff (ne c hc) (ne s hs),← map_mul,← map_mul,h]

variable [IsLocalRing R] [IsNoetherianRing R]

/-- 各成分で独立に選んだ分子・分母と共通分母での交点数を照合する。 -/
theorem exchange {u v b : R} (hv : v ≠ 0) (hb : b ≠ 0) (hu : ¬ IsUnit b)
    (hdim : ringKrullDim R = 2) (loc : Along u v b) :
    ∃ a c : R, c * u = v * a ∧ a ≠ 0 ∧ c ≠ 0 ∧
      (∀ P ∈ (Ideal.span {b}).minimalPrimes, a ∉ P ∧ c ∉ P) ∧
      ∀ r s : Ideal R → R,
        (∀ P ∈ (Ideal.span {b}).minimalPrimes, s P ∉ P ∧ s P * u = v * r P) →
        (∑ P ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {b})).toFinset,
          surfaceRationalIntersectionSummand (r P) (s P) b hb hdim P) =
          surfaceIntersectionNumber b a - surfaceIntersectionNumber b c := by
  classical
  obtain ⟨a,c,e,ha,hc,na,nc,proper⟩ := parameters hv hu hdim loc
  have ab := surfaceProperPair_radical a b hb hdim na hu (fun P h => (proper P h).1)
  have cb := surfaceProperPair_radical c b hb hdim nc hu (fun P h => (proper P h).2)
  refine ⟨a,c,e,ha,hc,proper,fun r s hr => ?_⟩
  rw [← surfaceRationalIntersectionNumber_eq_opposite_sub a c b hb hdim ab cb ha hc]
  unfold surfaceRationalIntersectionNumber
  apply Finset.sum_congr rfl
  intro P hP
  have hp : P ∈ (Ideal.span {b}).minimalPrimes := by simpa only [Set.Finite.mem_toFinset] using hP
  let := hp.isPrime
  have eq := ratio hv e (hr P hp).2 P (proper P hp).2 (hr P hp).1
  rw [surfaceRationalIntersectionSummand,dif_pos hp,
    surfaceRationalIntersectionSummand,dif_pos hp]
  unfold surfacePrimeRationalOrder
  simp only [← eq]

#print axioms exchange
end H4.Work.T04.Surface
end
