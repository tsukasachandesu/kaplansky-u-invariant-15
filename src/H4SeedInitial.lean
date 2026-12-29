import H4SeedFree
import H4SeedChern
import H4Truncated
import H4HironakaIAS

/-!
# K₀ 上の生成から初期値へ

基底を選び終わった空間は環の具体的な表示に依存しない。
通常の生成と、補正 Chow 群の初期条件を分けて記す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Kaplansky

namespace H4.LM.IAS
open Generic.Cycles Generic.Cycles.Frame Corrected Truncated

variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of K₀)} [LocallyOfFiniteType p]
  {X : Scheme.{0}} {ρ : CH P 0 →+ CH X 0} {D : Diagonal.Planes p} {l : Diagonal.Stage X P}
  {U Q : Op P} {s : Split}

/-- 分裂後の三係数の標準代表元。 -/
def splitCoeff (z : H4.R) : Coeff := ⟨z.a.val,z.b.val,z.c.val⟩

theorem splitCoeff_weight (z : H4.R) :
    (weight (splitCoeff z) : ZMod 8) = H4.R.detector z := by
  change _ = H4.R.value z
  simp [weight,splitCoeff,H4.R.value]

/-- v² = 4t² によって任意の読み取りは定数項を経由する。 -/
def lastComponent (w : Carrier P →+ ZMod 8) : CH P 8 →+ ZMod 8 where
  toFun z := w (0,0,(4 : ℤ) • z)
  map_zero' := by simp; exact w.map_zero
  map_add' x y := by
    rw [← w.map_add]
    apply congrArg w
    simp only [Prod.mk_add_mk,zero_add]
    exact congrArg (fun z : CH P 8 => ((0,0,z) : Carrier P)) (_root_.smul_add (4:ℤ) x y)

variable [QuasiCompact p] (qp : QuasiProjective p)
    (a : Diagonal.Chain D U Q 15 l ρ)
    (wh : Whitney U Q) {u : Terms p} (c : ChernLift (reduction u) s Q)
    (basis : s.BasisFacts)

include a wh basis in
/-- 補正群での初期生成条件。次数 8 の還元の核、読み取り写像、座標の
    互換性は引数に取らない。解消は IAS の定理から取得する。 -/
theorem initial_seed
    (h₂ : (corrected u).Formula (resolution p qp) 2)
    (h₅ : (corrected u).Formula (resolution p qp) 5)
    (x : (corrected u).M 2) :
    ∃ b e, same (splitCoeff (s.single (c.res x))) (generated b e) := by
  refine c.seed a.geometry.2 wh a.acyclic h₂ h₅
    basis (lastComponent c.weightMap) ?_ (fun z => splitCoeff (s.single (c.res z))) ?_ x
  · intro z _
    change c.weightMap (timesV P (timesV P z)) = c.weightMap (0,0,(4 : ℤ) • z.1)
    rw [square]
  · intro z; exact (c.weight_res _ z.property).trans (splitCoeff_weight _).symm

include a wh basis in
/-- 初期体での (H)。余次元 2, 5 の次数公式と主因子の関係を用いる。 -/
theorem initial_H
    (deg₂ : (corrected u).DegreeFormula (resolution p qp) 2)
    (deg₅ : (corrected u).DegreeFormula (resolution p qp) 5)
    (law₂ : (corrected u).DivisorLaw 2) (law₅ : (corrected u).DivisorLaw 5)
    (graph : (images p).GraphInput) (x : (corrected u).M 2) :
    s.lambda8 (c.res x) = 0 := by
  have k := (Kaplansky.kernel _).mpr (initial_seed qp a wh c basis
    (law₂.formula deg₂ graph) (law₅.formula deg₅ graph) x)
  change H4.R.detector (s.single (c.res x)) = 0
  rw [← splitCoeff_weight]
  have e : (weight (splitCoeff (s.single (c.res x))) : ZMod 8) = ((0 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simpa [H] using k
  exact e.trans (Int.cast_zero)

#print axioms initial_seed
#print axioms initial_H
end H4.LM.IAS
end
