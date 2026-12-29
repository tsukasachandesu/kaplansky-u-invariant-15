import H4EulerCartan
import H4EulerReadSquare
import H4EulerDescent

/-!
# 共通模型上の三つの合同式を切断積に適用する

表を任意としたまま、二つの代表と v の倍数の寄与を計算する。
追加の直交関係や解消、試験束は用いない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Eighth.Quadric H4.LM
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
open H4.Generic.Cycles.Frame H4.Work.T09 H4.Work.T09.Direct H4.Work.T17
open H4.Stacks433.Two H4.Stacks433.Two.Euler H4.Stacks433.Two.Universal
open H4.Work.FlagProbe.Plane H4.LM.Truncated
attribute [local instance] integral_model model_noetherian
open H4.LM.Corrected
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
open H4.Work.T09.GrNumbers H4.Work.T09.Seed H4.FlagTests
variable {τ : Symmetric.F →+* ℂ} (b : Direct.Tests (Target τ))

/-- 通常の Gr から制限した積を法 8 で読む。列番号は 0 から始める。 -/
abbrev entry (i j : Fin 20) : ZMod 8 := readWord b i (factors j)

def defect : Carrier Gr.fiber →+ Corrected.Triple :=
  obstruction.comp (Direct.after b (fromGeneric τ 8))

theorem defect_formula (x : Carrier Gr.fiber) :
    defect b x =
      let t := restrictAll (fromGeneric τ 8) x
      let a := Direct.read b 0 t.1
      let d := Direct.read b 1 t.1
      let y := Direct.read b 2 t.2.1
      let z := Direct.read b 8 t.2.2
      (4*a,2*(y-a),z+4*d) :=
  obstruction_row _ _ _ _

/-- 射影閉包の高次作用が偶数なので、任意の表で 4 倍の類は合同式を満たす。 -/
theorem defect_four {x : Carrier Gr.fiber} (hx : x ∈ fiberGroup.M 2) :
    defect b ((4 : ℤ) • x) = 0 := by
  obtain ⟨z,_,e⟩ := quadratic_half τ hx
  rw [map_zsmul,defect_formula]
  change (4 : ℤ) • ((4 : ZMod 8)*_,2*(_-_),
    Direct.read b 8 (fromGeneric τ 8 x.2.2) + 4*_) = _
  rw [e,map_zsmul]
  have k : ∀ a y u d : ZMod 8, (4 : ℤ) •
      (4*a,2*(y-a),(2 : ℤ) • u + 4*d) = 0 := by
    intro a y u d
    simp only [Prod.smul_mk,zsmul_eq_mul,Int.cast_ofNat,Prod.mk_eq_zero]
    have e : (8 : ZMod 8) = 0 := by decide
    refine ⟨?_,?_,?_⟩
    · linear_combination 2*a*e
    · linear_combination (y-a)*e
    · linear_combination (u+2*d)*e
  exact k _ _ _ _

theorem read_four (i : Fin 20) (l : List ℕ) (h : 4 ∣ Direct.scale l) :
    2 * readWord b i l = 0 := by
  have v := term_zero τ 8 2 l (mul_dvd_mul_left 2 h)
  have e := congrArg (Direct.read b i) v
  rw [map_zsmul,map_zsmul,map_zero,zsmul_eq_mul,Int.cast_ofNat] at e
  exact e

theorem read_linear (i : Fin 20) :
    2 * Direct.read b i (targetPair τ).2.1 =
      2 * (entry b i 6 - entry b i 5 + entry b i 3 - 5 * entry b i 2) := by
  have u := read_four b i [0,1,1] (by decide)
  have v := read_four b i [1,2] (by decide)
  change 2 * Direct.read b i (reduce 8 (targetPolynomial τ firstTerms)) = _
  simp only [targetPolynomial,firstTerms,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,map_add,map_zsmul,zsmul_eq_mul,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  change 2 * (1 * entry b i 6 + (-3 * readWord b i [0,1,1] + (-1 * entry b i 5 +
    (5 * readWord b i [1,2] + (1 * entry b i 3 + -5 * entry b i 2))))) = _
  linear_combination -3 * u + 5 * v

theorem defect_pair :
    defect b (classQ U) = (0,2 * (entry b 2 6 - entry b 2 5 + entry b 2 3 -
      5 * entry b 2 2 - entry b 0 0),0) := by
  rw [defect_formula,specialize_pair]
  have vanish (i : Fin 20) : 4 * Direct.read b i (targetPair τ).1 = 0 := by
    have e := congrArg (Direct.read b i) (pair_constant τ)
    rw [map_zsmul,map_zero,zsmul_eq_mul,Int.cast_ofNat] at e
    exact e
  dsimp only
  rw [vanish,pair_quadratic,map_zero,vanish,add_zero,mul_sub,read_linear,
    mul_sub 2 (_ - _) (entry b 0 0)]
  rfl

theorem defect_square :
    defect b Universal.square =
      (4 * entry b 0 1,4 * entry b 2 7 - 2 * entry b 0 1,
         readWord b 8 (List.replicate 8 0) + 4 * entry b 1 1) := by
  rw [defect_formula,specialize_square]
  change (_,2 * (Direct.read b 2 (reduce 8 ((2 : ℤ) • targetWord τ (factors 7))) -
    entry b 0 1),_) = _
  rw [map_zsmul,map_zsmul,zsmul_eq_mul,Int.cast_ofNat,mul_sub,← mul_assoc,
    show (2 : ZMod 8) * 2 = 4 by decide]
  rfl

#print axioms defect_four
#print axioms defect_pair
#print axioms defect_square


theorem defect_v (x : Carrier Gr.fiber) :
    defect b (vMap x) =
      (0,-4 * Direct.read b 2 (fromGeneric τ 8 x.1),
         -2 * Direct.read b 8 (fromGeneric τ 8 x.2.1)) := by
  rw [defect_formula]
  change (4 * Direct.read b 0 (fromGeneric τ 8 0),
    2 * (Direct.read b 2 (fromGeneric τ 8 ((-2 : ℤ) • x.1)) - Direct.read b 0 (fromGeneric τ 8 0)),
    Direct.read b 8 (fromGeneric τ 8 ((-2 : ℤ) • x.2.1)) +
      4 * Direct.read b 1 (fromGeneric τ 8 0)) = _
  simp only [map_zero,map_zsmul,zsmul_eq_mul,Int.cast_neg,Int.cast_ofNat,
    mul_zero,sub_zero,add_zero,← mul_assoc,show (2 : ZMod 8) * -2 = -4 by decide]

theorem defect_vv {x : Carrier Gr.fiber} (hx : x ∈ fiberGroup.M 8) :
    defect b (vMap (vMap x)) = 0 := by
  obtain ⟨z,_,e⟩ := top_half τ ((reduction fiberTerms).red_mem 8 hx)
  change fromGeneric τ 8 x.1 = (2 : ℤ) • reduce 8 z at e
  rw [defect_v]
  change ((0 : ZMod 8),-4 * Direct.read b 2 (fromGeneric τ 8 0),
    -2 * Direct.read b 8 (fromGeneric τ 8 ((-2 : ℤ) • x.1))) = _
  rw [map_zero,map_zero,mul_zero,map_zsmul,e,map_zsmul,map_zsmul]
  have van : ∀ a : ZMod 8, -2 * ((-2 : ℤ) • (2 : ℤ) • a) = 0 := by decide
  rw [van]
  rfl

theorem read_product_head (l : List ℕ) (pos : ∀ i ∈ l, 0 < i) (i : Fin 20) :
    Direct.read b i (fromGeneric τ 8 (Cuts.correctedWord l).1) = readWord b i (indices l) := by
  rw [(Cuts.correctedWord_spec l pos).2,target_fiber]
  rfl

theorem defect_five (l : List ℕ) (hl : l ∈ fiveLists) :
    defect b (vMap (Cuts.correctedWord l)) =
      (0,-4 * readWord b 2 (indices l),-Direct.read b 8
        (((shortCartan l).map (doubledWord τ)).sum)) := by
  have pos : ∀ w ∈ fiveLists, ∀ i ∈ w, 0 < i := by decide
  rw [defect_v,read_product_head b l (pos l hl),← short_table τ l hl,
    twice_apply,map_zsmul,zsmul_eq_mul,Int.cast_ofNat,neg_mul (2 : ZMod 8)]

#print axioms defect_vv
#print axioms defect_five

end H4.Stacks433.Eighth.ComplexModel
end
