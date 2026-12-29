import H4EulerIndexChart
import H4EulerTopSplit

/-!
# 補次数の整数交点を元の体で計算する

分裂してから 2 の冪で割るのと同じ整数を、元の体の次数から得る。
部分分裂で既に割れる因子を先に除いてから指数の下界を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
namespace H4.Stacks433.Two.Ground.Rational
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
attribute [local instance] noethStage stageIntegral rootsChar
variable {F K : Type} [Field F] [Field K]

open PointCut H4.Work.T09 Direct TopNumbers
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

def numerator (l : List ℕ) (x : CH (model f) 0) :=
  degreeOn f (applyList (Q f) l x)

def measure (j : Fin 20) (x : CH (model f) 0) :=
  rawTest ((Family.inclusion f).comp f) (split_even f) j (restriction f 0 x)

theorem scaled_measure (j : Fin 20) (x : CH (model f) 0) :
    Direct.scale (dualFactors j) * measure f j x =
      numerator f (dualFactors j) (TopNumbers.select f (Direct.index j).1 x) := by
  rw [measure,rawTest,AddMonoidHom.comp_apply,restriction_base,← select_base,
    test_scale,← apply_base,degree_base]
  rfl

theorem measure_map (b : F →+* K) (j : Fin 20) (x : CH (model f) 0) :
    measure (b.comp f) j (baseRes f b 0 x) = measure f j x := by
  apply mul_left_cancel₀ (scale_ne (dualFactors j))
  rw [scaled_measure,scaled_measure,← select_base,numerator,numerator,
    ← apply_base,degree_base]

def available (k : ℕ) : List ℕ → ℤ
  | [] => 1
  | i :: l => (if k ≤ i+1 then 2 else 1) * available k l

theorem available_factor {k : ℕ} (ev : EvenFrom f k) (l : List ℕ) (x : CH (model f) 0) :
    ∃ y, applyList (Q f) l x = available k l • y := by
  induction l generalizing x with
  | nil => exact ⟨x,(one_zsmul x).symm⟩
  | cons i l ih =>
    obtain ⟨z,hz⟩ : ∃ z, Q f (i+1) x = (if k ≤ i+1 then (2:ℤ) else 1) • z := by
      split
      · exact ev _ ‹_› x
      · exact ⟨_,(one_zsmul _).symm⟩
    obtain ⟨y,hy⟩ := ih z
    refine ⟨y,?_⟩
    change applyList (Q f) l (Q f (i+1) x) = _
    rw [hz,map_zsmul,hy,← mul_smul,available]

def guaranteed (h : ℕ) (l : List ℕ) : ℤ := available (h+2) l * 2^(h-1)

theorem index_measure {h : ℕ} (hi : IndexBound F h (EvenAlg (coeff f))) (le : h ≤ 6)
    (j : Fin 20) (x : CH (model f) 0) :
    guaranteed h (dualFactors j) ∣ Direct.scale (dualFactors j) * measure f j x := by
  obtain ⟨E,_,b,hb,ev⟩ := retain f hi le
  rw [← measure_map f b,scaled_measure,numerator]
  obtain ⟨z,hz⟩ := available_factor _ ev (dualFactors j)
    (TopNumbers.select (b.comp f) (Direct.index j).1 (baseRes f b 0 x))
  rw [hz,map_zsmul,zsmul_eq_mul,Int.cast_id]
  exact mul_dvd_mul_left _ (IndexDegree.model_degree _ _ hb z)

#print axioms scaled_measure
#print axioms measure_map
#print axioms index_measure


open H4.FlagTests

theorem split_measure (i : Fin 20) (x : CH (model f) 0) :
    (splitTests f).D i (restriction f 0 x) =
      ((weights i).map (fun t => t.1 * measure f t.2 x)).sum := by
  change TopNumbers.dual _ (split_even f) i _ = _
  rw [TopNumbers.dual]
  generalize weights i = l
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,AddMonoidHom.add_apply,
      AddMonoidHom.smul_apply,ih,zsmul_eq_mul,Int.cast_id]
    rfl

def allows (h : ℕ) (d : ℤ) (i : Fin 20) : Prop :=
  ∀ t ∈ weights i, d * Direct.scale (dualFactors t.2) ∣ t.1 * guaranteed h (dualFactors t.2)

instance (h : ℕ) (d : ℤ) (i : Fin 20) : Decidable (allows h d i) := by
  unfold allows
  infer_instance

theorem row_multiple {h : ℕ} (hi : IndexBound F h (EvenAlg (coeff f))) (le : h ≤ 6)
    {d : ℤ} {i : Fin 20} (ok : allows h d i) (x : CH (model f) 0) :
    d ∣ (splitTests f).D i (restriction f 0 x) := by
  rw [split_measure]
  apply List.dvd_sum
  intro a ha
  obtain ⟨⟨w,j⟩,ht,rfl⟩ := List.mem_map.mp ha
  have e : d * Direct.scale (dualFactors j) ∣ w *
      (Direct.scale (dualFactors j) * measure f j x) :=
    dvd_trans (ok (w,j) ht) (mul_dvd_mul_left _ (index_measure f hi le j x))
  rw [mul_left_comm,mul_comm d] at e
  exact (mul_dvd_mul_iff_left (scale_ne _)).mp e

theorem row_mod {h : ℕ} (hi : IndexBound F h (EvenAlg (coeff f))) (le : h ≤ 6)
    {d : ℤ} {i : Fin 20} (ok : allows h d i) (x : CH (model f) 8) :
    ∃ z : ZMod 8, Direct.read (splitTests f) i (restriction f 8 x) = d • z := by
  obtain ⟨y,rfl⟩ := reduce_surjective 8 x
  obtain ⟨z,hz⟩ := row_multiple f hi le ok y
  refine ⟨↑z,?_⟩
  rw [restriction8,mod8_reduce,Direct.read,splitTests,extract_dual,modEight_reduce]
  change ((↑((splitTests f).D i (restriction f 0 y))) : ZMod 8) = _
  rw [hz,Int.cast_mul,zsmul_eq_mul]

#print axioms split_measure
#print axioms row_multiple
#print axioms row_mod

end H4.Stacks433.Two.Ground.Rational
end
