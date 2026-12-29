import H4EulerGroundPair
import H4EulerPolarWhitney

/-!
# C7　分裂先の一乗作用の第八冪

実際の射影束の相対次元は 5 で、逆級数は 6 次で止まる。
四次以上の直交関係との組合せにより、八次に残るのは六つの積である。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.LM.BaseChange
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground.Split
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000

attribute [local instance] noethStage stageIntegral rootsChar
open H4.Stacks433.Two.Euler

variable {F : Type} [Field F] (f : K₀ →+* F)

theorem reciprocal_rank (m : ℤ) (j : ℕ) (hj : 6 < j) :
    Projective.chern (quotientAt f m) j = 0 := by
  have := charZero_stage f
  exact Projective.rank (bundle f) (hyperplane f) (atlas f) m hj

theorem quotient_step (m : ℤ) (n : ℕ) :
    let a := quotientAt f m
    Projective.chern a (n+2) =
      (-1)^(n+2) * a (n+2) + (a 1^2 - 2*a 2) * Projective.chern a n :=
  Polar.two_step _ (quotientAt_unit f m) (quotientAt_commute f m 1 2)
    (fun _ => rank_three f m) n

def eighthSum {G : Type} [AddCommGroup G] (a : ℕ → AddMonoid.End G) :=
  a 1^5*a 3 + a 1^3*a 5 + a 1*a 7 + 2*(a 1^4*a 4 + a 1^2*a 6 + a 8)

theorem power_eight (h : ∀ i, 2 ≤ i → q f i = 0) :
    q₈ f 1 ^ 8 = eighthSum (q₈ f) := by
  have e := products_of_even _ (q₈_even f h)
  rw [q₈_eq] at e ⊢
  exact Polar.eighth (quotientAt f 8) (quotientAt_unit f 8) (quotientAt_commute f 8)
    (fun _ => rank_three f 8) (reciprocal_rank f 8) e.single (fun i => e.double 2 i le_rfl)

theorem split_eighth :
    let a := q₈ ((Family.inclusion f).comp f)
    a 1 ^ 8 = eighthSum a :=
  power_eight _ (split_high f)

theorem closed_eighth [IsAlgClosed F] : q₈ f 1 ^ 8 = eighthSum (q₈ f) :=
  power_eight f (closed_high f)

#print axioms quotient_step
#print axioms reciprocal_rank
#print axioms split_eighth
#print axioms closed_eighth

section
variable {G : Type} [AddCommGroup G]

def eighthExpansion (c : AddMonoid.End G) (e : ℕ → G) : G :=
  (2 : ℤ) • ((c^5) (e 3) + (c^3) (e 5) + c (e 7)) +
  (4 : ℤ) • ((c^4) (e 4) + (c^2) (e 6) + e 8)

theorem expand (a : ℕ → AddMonoid.End G) (x : G) (e : ℕ → G)
    (half : ∀ i, 2 ≤ i → a i x = (2 : ℤ) • e i) :
    eighthSum a x = eighthExpansion (a 1) e := by
  let c := a 1
  rw [eighthSum,two_mul,← two_zsmul,AddMonoidHom.add_apply,AddMonoidHom.smul_apply]
  change (c^5) (a 3 x) + (c^3) (a 5 x) + c (a 7 x) +
    (2 : ℤ) • ((c^4) (a 4 x) + (c^2) (a 6 x) + a 8 x) = _
  rw [half 3 (by decide),half 5 (by decide),half 7 (by decide),half 4 (by decide),
    half 6 (by decide),half 8 (by decide)]
  simp only [map_zsmul,eighthExpansion,c]
  abel
end

abbrev ordinary₈ (w : Halves f) (i : ℕ) := reduce 8 (ordinary f w i)

theorem double₈ (w : Halves f) (i : ℕ) (hi : 2 ≤ i) :
    q₈ f i (reduce 8 (basePoint f)) = (2 : ℤ) • ordinary₈ f w i := by
  rw [← q₈_reduce,(coefficients f w i hi).2.2.2.1,map_zsmul]

theorem split_whitney :
    let g := (Family.inclusion f).comp f
    (q₈ g 1 ^ 8) (reduce 8 (basePoint g)) =
      eighthExpansion (q₈ g 1) (fun i => reduce 8 (splitClass f i)) := by
  dsimp only
  rw [show q₈ ((Family.inclusion f).comp f) 1 ^ 8 = _ from split_eighth f]
  exact expand _ _ _ (double₈ _ (finiteHalves f))

theorem closed_whitney [IsAlgClosed F] :
    (q₈ f 1 ^ 8) (reduce 8 (basePoint f)) =
      eighthExpansion (q₈ f 1) (ordinary₈ f (closedHalves f)) := by
  rw [closed_eighth]
  exact expand _ _ _ (double₈ _ (closedHalves f))

#print axioms split_whitney
#print axioms closed_whitney

end H4.Stacks433.Two.Ground.Split
end
