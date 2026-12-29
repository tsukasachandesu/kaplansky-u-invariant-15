import H4EighthRestrict

/-! # 普通の Gr の全 20 列を共通模型上の一因子の試験から得る

Gr の整数 Chow 群で作用を選ぶ。共通模型への制限と試験束への移動を
合成した後にだけ、素サイクル上で通常の Chern 作用と比較する。
第 8 列を含む全列の法 8 での読み取りは同じ帰納法に従う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T05.Weight H4.Work.FlagProbe.Plane
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T09.GrNumbers H4.Work.T10 H4.Work.T17
namespace H4.CommonField.Eighth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
attribute [local instance] integral_model model_noetherian

abbrev grGrading : UniformCovers Gr.scheme :=
  uniform_of_dimension_formula (Low.graded_of_finiteType Gr.structureMap)

variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    (U : ℕ → AddMonoid.End G)

abbrev grWord (j : Fin 20) : G := column grGrading U j

namespace Sweeps
variable (S : Sweeps τ E)

/-- 一因子を移す。余次元 8 の一因子で必要な入力は余次元 0 の素サイクルのみ。 -/
def Step : Prop :=
  ∀ a b (h : Shape a b), let B := S.row a b h
    ∀ n p : ℕ, n+(p+1) ≤ 8 → ∀ y : Gr.scheme, Order.coheight y = n →
      B.move (specializeGr τ (shift grGrading U (p+1) (prime 0 y))) =
        fiberC B.qp B.π B.line (p+1) (B.move (specializeGr τ (prime 0 y)))

variable {U S}

theorem Step.word (s : Step U S) {a b : ℕ} (h : Shape a b) (j : Fin 20) :
    let B := S.row a b h
    B.move (specializeGr τ (grWord U j)) =
      applyList (fiberC B.qp B.π B.line) (factors j) (start B.π) := by
  let B := S.row a b h
  let t := B.move.comp (specializeGr τ)
  let c := fiberC B.qp B.π B.line
  have one (n p : ℕ) (hp : n+(p+1) ≤ 8) (x : G) (hx : x ∈ degree Gr.scheme 0 n) :
      t (shift grGrading U (p+1) x) = c (p+1) (t x) := by
    obtain ⟨z,hz,rfl⟩ := hx
    apply sub_eq_zero.mp
    change cl 0 z ∈ (t.comp (shift grGrading U (p+1)) - (c (p+1)).comp t).ker
    apply Low.of_primes
    intro y hy
    exact sub_eq_zero.mpr (s a b h n p hp y (hz y hy))
  have all (l : List ℕ) (n : ℕ) (bound : n+l.sum+l.length ≤ 8)
      (x : G) (hx : x ∈ degree Gr.scheme 0 n) :
      t (applyList (shift grGrading U) l x) = applyList c l (t x) := by
    induction l generalizing n x with
    | nil => rfl
    | cons p l ih =>
      rw [List.sum_cons,List.length_cons] at bound
      change t (applyList (shift grGrading U) l (shift grGrading U (p+1) x)) =
        applyList c l (c (p+1) (t x))
      rw [ih (n+(p+1)) (by omega) _ (shift_mem _ _ _ _ _ hx),one n p (by omega) x hx]
  have h0 : prime 0 (genericPoint Gr.scheme) ∈ degree Gr.scheme 0 0 :=
    ⟨_,Low.single_hom (k:=0) (by rw [Nat.cast_zero]; exact Curve.generic_height),rfl⟩
  have bound : 0+(factors j).sum+(factors j).length ≤ 8 := by
    rw [Nat.zero_add,(sizes j).1]
    exact (show ∀ i : Fin 20, (index i).1 ≤ 8 by decide) j
  have eq := all (factors j) 0 bound _ h0
  have e : t (prime 0 (genericPoint Gr.scheme)) = start B.π :=
    (congrArg B.move (specialize_unit τ)).trans B.unit
  rw [e] at eq
  exact eq

theorem Step.ordinary (s : Step U S) :
    S.Ordinary (specializeGr τ (grWord U 8)) := by
  refine ⟨specialize_degree τ _ (column_degree grGrading U 8),?_⟩
  intro a b h _
  exact s.word h 8

theorem Step.measure (s : Step U S) (j : Fin 20) (hj : j ≠ 8)
    (i : Fin 20) (r : Fin 3) (hr : r ≤ (index i).2.2) :
    S.R (index i).1 (index i).2.1 r (specializeGr τ (grWord U j)) =
    S.R (index i).1 (index i).2.1 r
      (scale (factors j) • S.moments.tests.word j) := by
  have u : Used (index i).1 (index i).2.1 r := ⟨i,rfl,rfl,hr⟩
  rw [R,dif_pos u]
  let B := S.row _ _ (shape_used _ _ _ u)
  have hw : S.moments.tests.word j = column (grading τ) E j := if_neg hj
  rw [hw,map_zsmul,zsmul_eq_mul,Int.cast_id]
  have hd := specialize_degree τ _ (column_degree grGrading U j)
  by_cases eq : (index j).1 = (index i).1
  · rw [B.valueBelow _ _ j (below j hj) eq]
    unfold Trial.measure
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      project_on_degree _ _ _ hd,if_pos eq,s.word _ j,class_formula]
  · unfold Trial.measure
    simp only [grWord,AddMonoidHom.comp_apply,project_on_degree _ _ _ hd,
      project_on_degree _ _ _ (column_degree (grading τ) E j),if_neg eq,map_zero,mul_zero]

theorem Step.read_word (s : Step U S) (j i : Fin 20) :
    Direct.read S.moments.tests i (fromGeneric τ 8 (toFiber (grWord U j))) =
    Direct.read S.moments.tests i (scale (factors j) • col S.moments.tests j) := by
  rw [specialize_reduce]
  by_cases hj : j = 8
  · subst j
    rw [S.read_ordinary _ s.ordinary,map_zsmul,read_col]
    split <;> decide
  · have h := S.read_equal _ _ (s.measure j hj) i
    rw [map_zsmul] at h
    exact h

/-- 全列の Chow 類の一致も、第 8 列の二倍公式も仮定しない。 -/
theorem Step.table (s : Step U S) (m : GrNumbers.Tests) (K : Set Three)
    (span : ∀ x ∈ degree Gr.scheme 0 2, ∀ y ∈ degree Gr.scheme 0 5,
      ∀ z ∈ degree Gr.scheme 0 8, (x,y,z) ∈ AddSubgroup.closure
        (Set.range (fun i => place (index i).1 (grWord U i)) ∪ K))
    (values : ∀ i, profile m (place (index i).1 (grWord U i)) = score i)
    (vanish : ∀ v ∈ K, obstruction (Direct.probe S.moments.tests
        (GrNumbers.specialize (fromGeneric τ 8) v)) = profile m v) :
    TableMod m (after S.moments.tests (fromGeneric τ 8)) := by
  let b := S.moments.tests
  let f := (obstruction.comp (Direct.probe b)).comp (GrNumbers.specialize (fromGeneric τ 8))
  have h : AddSubgroup.closure (Set.range (fun i => place (index i).1 (grWord U i)) ∪ K) ≤
      (f - profile m).ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro v hv
    change f v - profile m v = 0
    apply sub_eq_zero.mpr
    rcases hv with ⟨i,rfl⟩ | hv
    · rw [values,← scaled_column b i]
      apply congrArg obstruction
      change Direct.probe b (GrNumbers.specialize (fromGeneric τ 8)
        (place (index i).1 (grWord U i))) = _
      simp only [b,place,Direct.probe,GrNumbers.specialize,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      split_ifs <;> simp only [s.read_word,show toFiber 0 = 0 by simp [toFiber],map_zero]
    · exact vanish _ hv
  intro x hx y hy z hz
  exact sub_eq_zero.mp (show f (x,y,z) - profile m (x,y,z) = 0 from h (span x hx y hy z hz))

#print axioms Step.word
#print axioms Step.ordinary
#print axioms Step.read_word
#print axioms Step.table
end Sweeps
end H4.CommonField.Eighth
end
