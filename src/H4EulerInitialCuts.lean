import H4EulerCutChange
import H4EulerInitial
import H4EulerActual

/-!
# 初期体から分裂先までの補正付き作用

初期体上の五次元射影束から切断を始め、対角化、分裂体、体の拡大で
通常類と二つの補正成分を同じ写像で移す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.Work.T05 H4.Work.T06 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Two.Ground
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 230000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

local instance : AlgebraicGeometry.IsNoetherian Gr.ground := Diagonal.noeth Gr.groundMap
local instance : IsIntegral Gr.ground := integral_ground
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
open H4.Work.T10 H4.Work.T05.OnFiber
open H4.LM.BaseChange
attribute [local instance] noethStage stageIntegral rootsChar

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (σ : F →+* E)

abbrev sectionOp (n : ℕ) : AddMonoid.End (Carrier (model f)) :=
  letI := charZero_stage f
  cuts (bundle f) (hyperplane f) (chernData (Cotangent.models (Family.proj f))) n

abbrev splitOp := sectionOp ((Family.inclusion f).comp f)

theorem base_section (n : ℕ) (z : Carrier (model f)) :
    restrictAll (baseRes f σ 8) (sectionOp f n z) =
      sectionOp (σ.comp f) n (restrictAll (baseRes f σ 8) z) := by
  have := charZero_stage f
  have := charZero_stage (σ.comp f)
  rw [baseRes8]
  exact transport_cuts _ _ _ _ (atlas f) (atlas (σ.comp f)) (baseRes f σ 0)
    (by rw [← quotient_action,← quotient_action]; exact base_quotient f σ)
    (Cotangent.models _) (Cotangent.models _) n z

theorem restriction_section (n : ℕ) (z : Carrier (model f)) :
    restrictAll (restriction f 8) (sectionOp f n z) =
      splitOp f n (restrictAll (restriction f 8) z) :=
  base_section f (Family.inclusion f) n z

theorem split_section (n : ℕ) (z : Carrier (splitModel f)) :
    restrictAll (splitRes f σ 8) (splitOp f n z) =
      splitOp (σ.comp f) n (restrictAll (splitRes f σ 8) z) := by
  rw [splitRes8]
  exact transport_cuts _ _ _ _ (atlas ((Family.inclusion f).comp f))
    (atlas ((Family.inclusion (σ.comp f)).comp (σ.comp f))) (splitRes f σ 0)
    (by rw [← quotient_action,← quotient_action]; exact split_quotient f σ)
    (Cotangent.models _) (Cotangent.models _) n z

theorem ray_quotient :
    A3.act Gr.scalar 0 (A4.segreSeries Six.projectivization Six.ray 5) =
      B.TwoGeneration.Q := by
  rw [segre _ _ Six.ray_charts,Six.ray_moments]

abbrev fiberOp := cuts Six.projectivization Six.ray (chernData D5.genericModels)

theorem h_section (n : ℕ) (z : Carrier (model (RingHom.id K₀))) :
    restrictAll (Initial.h 8) (sectionOp (RingHom.id K₀) n z) =
      fiberOp n (restrictAll (Initial.h 8) z) := by
  rw [h_eight]
  exact transport_cuts _ _ _ _ (atlas (RingHom.id K₀)) Six.ray_charts (Initial.h 0)
    (by rw [← quotient_action,ray_quotient]; exact h_quotient)
    (Cotangent.models _) D5.genericModels n z

theorem s_section (n : ℕ) (z : Carrier Gr.fiber) :
    restrictAll (Initial.s 8) (fiberOp n z) =
      splitOp Initial.toGeneric n (restrictAll (Initial.s 8) z) := by
  rw [s_eight]
  exact transport_cuts _ _ _ _ Six.ray_charts
    (atlas ((Family.inclusion Initial.toGeneric).comp Initial.toGeneric)) (Initial.s 0)
    (by rw [ray_quotient,← quotient_action]; exact s_quotient)
    D5.genericModels (Cotangent.models _) n z

theorem actual (i : ℕ) : Euler.actual.op i = fiberOp (5+i) :=
  (Euler.actual_op i).trans (Six.ray_corrected i)

theorem h_corrected (i : ℕ) (z : Carrier (model (RingHom.id K₀))) :
    restrictAll (Initial.h 8) (sectionOp (RingHom.id K₀) (5+i) z) =
      Euler.actual.op i (restrictAll (Initial.h 8) z) := by
  rw [actual,h_section]

theorem s_corrected (i : ℕ) (z : Carrier Gr.fiber) :
    restrictAll (Initial.s 8) (Euler.actual.op i z) =
      splitOp Initial.toGeneric (5+i) (restrictAll (Initial.s 8) z) := by
  rw [actual,s_section]

#print axioms base_section
#print axioms restriction_section
#print axioms split_section
#print axioms h_section
#print axioms s_section
#print axioms h_corrected
#print axioms s_corrected

abbrev action : ℕ → AddMonoid.End (CH (model f) 0) := Q f

/-- 旗の射影束で切断を 5+i 回行う。三成分とも整数の商束作用から計算する。 -/
theorem field_integral (i : ℕ) (x : CH (model f) 0) :
    letI := charZero_stage f
    cutValue 0 (bundle f) (hyperplane f) (5+i) x =
      (Q f i x, firstPolynomial (action f) i x, secondPolynomial 5 (action f) i x) := by
  have := charZero_stage f
  have e := cut_value 0 _ _ (atlas f) i x
  dsimp only at e
  rw [← quotient_action] at e
  exact e

theorem field_coefficients (i : ℕ) (x : CH (model f) 0) :
    sectionOp f (5+i) (constTerm (model f) (reduce 8 x)) =
      (reduce 8 (Q f i x), reduce 8 (firstPolynomial (action f) i x),
        reduce 8 (secondPolynomial 5 (action f) i x)) := by
  have := charZero_stage f
  have e := cuts_from_integers (bundle f) (hyperplane f) (Cotangent.models _) (5+i) x
  dsimp only at e
  rw [field_integral] at e
  exact e

theorem field_head (i : ℕ) (x : CH (model f) 8) :
    (sectionOp f (5+i) (constTerm (model f) x)).1 = mod8 (Q f i) x := by
  obtain ⟨y,rfl⟩ := reduce_surjective 8 x
  rw [field_coefficients,mod8_reduce]

theorem split_head (i : ℕ) (x : CH (splitModel f) 8) :
    (splitOp f (5+i) (constTerm (splitModel f) x)).1 = mod8 (splitQ f i) x :=
  field_head ((Family.inclusion f).comp f) i x

#print axioms field_integral
#print axioms field_coefficients
#print axioms field_head
#print axioms split_head

theorem integral_vanish (m : ℤ) (x : CH (model f) m) :
    letI := charZero_stage f
    cutValue m (bundle f) (hyperplane f) 0 x = 0 := by
  have := charZero_stage f
  exact integral_zero m _ _ (atlas f) (by decide) x

theorem field_vanish {n : ℕ} (hn : n ≤ 1) : sectionOp f n = 0 := by
  have := charZero_stage f
  exact Hyperplane.below_zero _ _ (atlas f) (Cotangent.models _) (by omega)

theorem split_vanish {n : ℕ} (hn : n ≤ 1) : splitOp f n = 0 :=
  field_vanish ((Family.inclusion f).comp f) hn

theorem fiber_vanish {n : ℕ} (hn : n ≤ 1) : fiberOp n = 0 :=
  Hyperplane.below_zero _ _ Six.ray_charts D5.genericModels (by omega)

#print axioms integral_vanish
#print axioms field_vanish
#print axioms split_vanish
#print axioms fiber_vanish

end H4.Stacks433.Two.Ground
end
