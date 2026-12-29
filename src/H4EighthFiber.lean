import H4EighthWords
import H4Work05ParitySpan

/-! # 一般ファイバーの法 2 の生成から整数値の偶性を導く

普通の Gr からは次数を保つ制限だけを使う。商束の作用と試験束の比較は
一般ファイバー上の積に対して行う。六段の局所化は法 2 で十分である。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Kap15 Kaplansky
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM.Truncated H4.LM.BaseChange H4.FlagTests
open H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T09 H4.Work.T09.Direct
open H4.Work.T09.GrNumbers H4.Work.T10 H4.Work.T17
namespace H4.CommonField.Eighth.Sweeps
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
attribute [local instance] integral_model model_noetherian
variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} {u : Op Gr.fiber}

theorem restrict_degree {d x} (hx : x ∈ degree Gr.scheme 0 d) :
    Gr.restrictCH x ∈ degree Gr.fiber 0 d := by
  have : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth OnFiber.fieldMap
  obtain ⟨z,hz,rfl⟩ := hx
  change Gr.restrictCH (cl 0 z) ∈ degree Gr.fiber 0 d
  rw [forget_cl]
  refine ⟨_,?_,rfl⟩
  intro t ht
  rw [pull_value] at ht
  split at ht
  · exact (coheight_generic Eighth.forget t (by assumption)).trans (hz _ ht)
  · exact (ht rfl).elim

theorem fromGeneric_degree {d x} (hx : x ∈ degree Gr.fiber 0 d) :
    fromGeneric τ 0 x ∈ degree (Target τ) 0 d := by
  obtain ⟨v,hv,rfl⟩ := Gr.restrict_onto d hx
  exact specialize_degree τ d hv

/-- 三つの次数で、一般ファイバーの積の法 2 の生成しか使わない。 -/
theorem WordStep.even_of_span
    (s : WordStep (quotientChern (chern u)) (fromGeneric τ 0) S)
    (span : ∀ d, d = 2 ∨ d = 5 ∨ d = 8 → Parity.Spans u d) :
    EvenReads S.moments.tests := by
  have unit : fromGeneric τ 0 (prime 0 (genericPoint Gr.fiber)) =
      prime 0 (genericPoint (Target τ)) := by
    rw [← Gr.restrict_unit]
    exact specialize_unit τ
  have deg : ∀ {d x}, Word (quotientChern (chern u)) d x →
      fromGeneric τ 0 x ∈ degree (Target τ) 0 d := by
    intro d x w
    apply fromGeneric_degree
    exact word_degree (fun j _ _ => Weight.shift_mem OnFiber.uniform u j) w
  intro i hi x hx
  obtain ⟨v,hv,e⟩ := span (index i).1 (by rcases hi with rfl|rfl|rfl <;> decide)
    _ (restrict_degree hx)
  obtain ⟨z,hz⟩ := (reduce_exact 2 (Gr.restrictCH x - v)).mp (by rw [map_sub,e,sub_self])
  let b := S.moments.tests
  let f := (extract b.D b.word i).comp (fromGeneric τ 0)
  have even : 2 ∣ f v := s.even_words unit deg i hi (Parity.quotient_words u _ hv)
  change 2 ∣ f (Gr.restrictCH x)
  rw [sub_eq_iff_eq_add.mp hz,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id]
  exact dvd_add (dvd_mul_right _ _) even

theorem WordStep.even_of_parity
    (s : WordStep (quotientChern (chern u)) (fromGeneric τ 0) S) (h : Parity.Tests u) :
    EvenReads S.moments.tests :=
  s.even_of_span fun d hd => Parity.mod_two u h d (by omega)

theorem WordStep.fifteen_of_parity
    (s : WordStep (quotientChern (chern u)) (fromGeneric τ 0) S) (h : Parity.Tests u)
    (terms : ∀ {F : Type} [Field F] (g : K₀ →+* F), Terms (Family.proj g))
    (two : TwoTests (readTests _ (s.even_of_parity h)) (terms (RingHom.id K₀)))
    (five : FiveTest (readTests _ (s.even_of_parity h)) (terms (RingHom.id K₀)))
    (pres : Preservation @terms S.moments.tests) : KaplanskyUInvariant.IsUInvariant 15 :=
  S.fifteen_of_table @terms _ (read_table _ (s.even_of_parity h)) two five pres

#print axioms restrict_degree
#print axioms fromGeneric_degree
#print axioms WordStep.even_of_span
#print axioms WordStep.even_of_parity
#print axioms WordStep.fifteen_of_parity
end H4.CommonField.Eighth.Sweeps
end
