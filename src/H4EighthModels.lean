import H4D5Canonical
import H4EighthFaces
import H4EighthBoundary

/-! # 余接束の射影化から三行の試験に使う補正項を固定する -/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Kaplansky
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Frame
open H4.Generic.Cycles.Diagonal H4.LM.Truncated H4.Work.T05.OnFiber
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T09.GrNumbers H4.Work.T10 H4.Work.T17
open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
namespace H4.Stacks433.Eighth
set_option maxHeartbeats 900000

/-- D5.initial と D5.along で用いるものと同じ補正項を取る。 -/
def towerTerms {F : Type} [Field F] (f : K₀ →+* F) : Terms (Family.proj f) :=
  D5.terms @D5.allModels f

theorem fifteen
    {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} {u : Op Gr.fiber}
    (s : WordStep (quotientChern (chern u)) (fromGeneric τ 0) S) (h : Parity.Tests u)
    (two : TwoTests (readTests _ (s.even_of_parity h)) (towerTerms (RingHom.id K₀)))
    (five : FiveTest (readTests _ (s.even_of_parity h)) (towerTerms (RingHom.id K₀)))
    (pres : Preservation @towerTerms S.moments.tests) : KaplanskyUInvariant.IsUInvariant 15 :=
  s.fifteen_of_parity h @towerTerms two five pres

open H4.Work.T05.OnFiber.Projective (sixChern FaceSteps InfinitySteps)

/-- 第 0 段の射影閉包で作用を固定し、六段の核・境界と商束の比較を消去する。 -/
theorem fifteen_of_cuts
    {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} (s : LineStep (chern sixChern) (fromGeneric τ 0) S)
    (faces : FaceSteps) (flag : InfinitySteps)
    (two : TwoTests (readTests _ (s.even_of_cuts faces flag)) (towerTerms (RingHom.id K₀)))
    (five : FiveTest (readTests _ (s.even_of_cuts faces flag)) (towerTerms (RingHom.id K₀)))
    (pres : Preservation @towerTerms S.moments.tests) : KaplanskyUInvariant.IsUInvariant 15 :=
  fifteen s.wordStep (Projective.six_tests faces flag) two five pres

open H4.Work.T05.OnFiber.Projective (FaceCharts InfinityCharts face_steps infinity_steps)

/-- 面と無限遠の座標表示から、切断・生成・終端次数を計算する経路。 -/
theorem fifteen_of_coordinates
    {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} (s : LineStep (chern sixChern) (fromGeneric τ 0) S)
    (faces : FaceCharts) (flag : InfinityCharts)
    (two : TwoTests (readTests _ (s.even_of_cuts (face_steps faces) (infinity_steps flag)))
      (towerTerms (RingHom.id K₀)))
    (five : FiveTest (readTests _ (s.even_of_cuts (face_steps faces) (infinity_steps flag)))
      (towerTerms (RingHom.id K₀)))
    (pres : Preservation @towerTerms S.moments.tests) : KaplanskyUInvariant.IsUInvariant 15 :=
  fifteen_of_cuts s (face_steps faces) (infinity_steps flag) two five pres

/-- 既選列の面は構成済み。六段の切断に必要な残りの座標入力は無限遠だけ。 -/
theorem fifteen_of_infinity
    {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} (s : LineStep (chern sixChern) (fromGeneric τ 0) S)
    (flag : InfinityCharts)
    (two : TwoTests (readTests _ (s.even_of_cuts Projective.face_cuts (infinity_steps flag)))
      (towerTerms (RingHom.id K₀)))
    (five : FiveTest (readTests _ (s.even_of_cuts Projective.face_cuts (infinity_steps flag)))
      (towerTerms (RingHom.id K₀)))
    (pres : Preservation @towerTerms S.moments.tests) : KaplanskyUInvariant.IsUInvariant 15 :=
  fifteen_of_cuts s Projective.face_cuts (infinity_steps flag) two five pres

/-- 部分束側の六段の核・境界の法 2 の条件。幾何データは一切引数に取らない。 -/
theorem parity_six : Parity.Tests sixChern :=
  Projective.six_tests Projective.face_cuts Projective.infinity_cuts

theorem even_of_line
    {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} (s : LineStep (chern sixChern) (fromGeneric τ 0) S) :
    EvenReads S.moments.tests :=
  s.wordStep.even_of_parity parity_six

/-- 六段の面と無限遠を実際に構成した後の第 8 列の判定。 -/
theorem fifteen_of_line
    {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} (s : LineStep (chern sixChern) (fromGeneric τ 0) S)
    (two : TwoTests (readTests _ (even_of_line s)) (towerTerms (RingHom.id K₀)))
    (five : FiveTest (readTests _ (even_of_line s)) (towerTerms (RingHom.id K₀)))
    (pres : Preservation @towerTerms S.moments.tests) : KaplanskyUInvariant.IsUInvariant 15 :=
  fifteen s.wordStep parity_six two five pres

#print axioms parity_six
#print axioms even_of_line
#print axioms fifteen_of_line
#print axioms fifteen_of_infinity
#print axioms towerTerms
#print axioms fifteen
#print axioms fifteen_of_cuts
#print axioms fifteen_of_coordinates
end H4.Stacks433.Eighth
end
