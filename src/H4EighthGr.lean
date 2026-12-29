import H4CommonGrNumbers
import H4Work09GrColumns
import H4Work03Proper
import H4EighthGeometry
import H4EighthNames
import H4EighthChern

/-! # 共通の試験と普通の Gr の整数交点をつなぐ
通常の第 8 Chern 類は測定値で比較する。入射類の整数の 2 倍公式は不要。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Kaplansky
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Flag H4.Work.FlagProbe.Plane H4.LM.Truncated
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T09.GrNumbers H4.Work.T10 H4.Work.T17
namespace H4.CommonField.Eighth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
attribute [local instance] integral_model model_noetherian

/-- Trial.descent をチャートから埋める。 -/
theorem trial_descent {k : Type} [Field k] {a b : ℕ} {X : Scheme.{0}}
    {π : X ⟶ prod k a b} {L : Frames X} (charts : Charts π L) :
    DivisorCriterion (π ≫ baseP k a b) := by
  have := charts.proper
  exact H4.Work.T03.criterion (𝟙 _) _

namespace Sweeps
variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    (S : Sweeps τ E)

theorem table (m : GrNumbers.Tests) (X : Fin 20 → G) (K : Set Three)
    (span : ∀ x ∈ degree Gr.scheme 0 2, ∀ y ∈ degree Gr.scheme 0 5,
      ∀ z ∈ degree Gr.scheme 0 8, (x,y,z) ∈ AddSubgroup.closure
        (Set.range (fun i => place (index i).1 (X i)) ∪ K))
    (cols : ∀ i, i ≠ 8 → fromGeneric τ 8 (toFiber (X i)) =
      scale (factors i) • col S.moments.tests i)
    (ordinary : ∃ Q, S.Ordinary Q ∧ fromGeneric τ 8 (toFiber (X 8)) = reduce 8 Q)
    (values : ∀ i, profile m (place (index i).1 (X i)) = score i)
    (vanish : ∀ v ∈ K, obstruction (probe S.moments.tests (GrNumbers.specialize (fromGeneric τ 8) v)) =
      profile m v) : TableMod m (after S.moments.tests (fromGeneric τ 8)) := by
  let s := fromGeneric τ 8
  let f := (obstruction.comp (probe S.moments.tests)).comp (GrNumbers.specialize s)
  have h : AddSubgroup.closure (Set.range (fun i => place (index i).1 (X i)) ∪ K) ≤
      (f - profile m).ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro v hv
    change f v - profile m v = 0
    apply sub_eq_zero.mpr
    rcases hv with ⟨i,rfl⟩ | hv
    · have eq : GrNumbers.specialize s (place (index i).1 (X i)) =
          place (index i).1 (s (toFiber (X i))) := by
        have part (d : ℕ) : s (toFiber (if (index i).1 = d then X i else 0)) =
            if (index i).1 = d then s (toFiber (X i)) else 0 := by split <;> simp [toFiber]
        simp only [place,GrNumbers.specialize,AddMonoidHom.coe_mk,ZeroHom.coe_mk,part]
      change obstruction (Direct.probe S.moments.tests (GrNumbers.specialize s (place (index i).1 (X i)))) = _
      rw [eq,values]
      by_cases hi : i = 8
      · subst i
        obtain ⟨Q,q,e⟩ := ordinary
        change obstruction (Direct.probe S.moments.tests (0,0,fromGeneric τ 8 (toFiber (X 8)))) = _
        rw [e]
        simp only [Direct.probe,AddMonoidHom.coe_mk,ZeroHom.coe_mk,obstruction_row,map_zero,S.read_ordinary Q q]
        decide
      · rw [show s (toFiber (X i)) = _ from cols i hi,scaled_column]
    · exact vanish _ hv
  intro x hx y hy z hz
  exact sub_eq_zero.mp (show f (x,y,z) - profile m (x,y,z) = 0 from h (span x hx y hy z hz))

theorem fifteen_of_table (terms : ∀ {F : Type} [Field F] (g : K₀ →+* F), Terms (Family.proj g))
    (m : GrNumbers.Tests) (t : TableMod m (after S.moments.tests (fromGeneric τ 8)))
    (two : TwoTests m (terms (RingHom.id K₀))) (five : FiveTest m (terms (RingHom.id K₀)))
    (pres : Preservation @terms S.moments.tests) : KaplanskyUInvariant.IsUInvariant 15 :=
  CommonField.fifteen_of_gr @terms S.moments.tests m t two five pres S.detects

#print axioms trial_descent
#print axioms table
#print axioms fifteen_of_table
end Sweeps
end H4.CommonField.Eighth
end
