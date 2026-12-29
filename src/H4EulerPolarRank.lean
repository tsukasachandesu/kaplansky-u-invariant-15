import H4EulerPolarPlane
import H4EulerPolarConvolution

/-!
# C7　直交商の階数三の関係

対角二次形式を分裂させずに二直線の直交から証明する。
任意の拡大体上で、Q(t)Q(−t) の四次以上はすべて消える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Work.T04.Hyperplane
open H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
attribute [local instance] noethStage stageIntegral rootsChar
local instance : AlgebraicGeometry.IsNoetherian Gr.ground := Diagonal.noeth Gr.groundMap
local instance : IsIntegral Gr.ground := integral_ground


namespace Split
open H4.Stacks433.EulerGeometry.Polar

variable {F : Type} [Field F] (f : K₀ →+* F)

abbrev quotientAt (m : ℤ) : ℕ → AddMonoid.End (CH (model f) m) :=
  letI := charZero_stage f
  fun i => momAt m (bundle f) (hyperplane f) (5+i)

theorem quotientAt_unit (m : ℤ) : quotientAt f m 0 = 1 := by
  have := charZero_stage f
  exact DFunLike.ext _ _ (normalized_at m _ _ (atlas f).fibers).2

theorem quotientAt_commute (m : ℤ) (i j : ℕ) :
    Commute (quotientAt f m i) (quotientAt f m j) := by
  have := charZero_stage f
  exact moments_commute m _ _ _ _ (5+i) (5+j)

theorem rank_three (m : ℤ) {n : ℕ} (hn : 4 ≤ n) : alternating (quotientAt f m) n = 0 := by
  have := charZero_stage f
  apply shifted_pair m _ _ (atlas f).fibers
  exact later _ _ (self_product f m) (right_nil (bundle f) (top f) m) (by omega)

theorem quotientAt_integral : quotientAt f 0 = Q f := by
  have := charZero_stage f
  funext i
  rw [quotient_moments,A4.moments,A3.hyper_eq]


theorem orthogonal_four (m : ℤ) :
    let q := quotientAt f m
    2*q 4 - 2*q 1*q 3 + q 2^2 = 0 :=
  degree_four (quotientAt_unit f m) (quotientAt_commute f m) (rank_three f m le_rfl)

theorem orthogonal_six (m : ℤ) :
    let q := quotientAt f m
    2*q 6 - 2*q 1*q 5 + 2*q 2*q 4 - q 3^2 = 0 :=
  degree_six (quotientAt_unit f m) (quotientAt_commute f m) (rank_three f m (by decide))

#print axioms rank_three
#print axioms quotientAt_integral
#print axioms orthogonal_four
#print axioms orthogonal_six

theorem orthogonal_quotient {n : ℕ} (hn : 4 ≤ n) :
    alternating (Ground.action f) n = 0 := by
  have h := rank_three f 0 hn
  rw [quotientAt_integral] at h
  exact h

theorem quotient_four :
    let c := Ground.action f
    2*c 4 - 2*c 1*c 3 + c 2^2 = 0 := by
  have h := orthogonal_four f 0
  rw [quotientAt_integral] at h
  exact h

theorem quotient_six :
    let c := Ground.action f
    2*c 6 - 2*c 1*c 5 + 2*c 2*c 4 - c 3^2 = 0 := by
  have h := orthogonal_six f 0
  rw [quotientAt_integral] at h
  exact h

#print axioms orthogonal_quotient
#print axioms quotient_four
#print axioms quotient_six

end Split
end H4.Stacks433.Two.Ground
end
