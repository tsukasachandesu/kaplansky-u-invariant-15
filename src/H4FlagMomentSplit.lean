import H4FlagMomentDegrees
import H4Work10CoordinatesSplit

/-! # 有限分裂体上の実際の対角模型での整数交点
試験束の選択は基底の次元対 (a,b) だけに依存させる。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T10.Family
namespace H4.Work.T09.Direct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {F : Type} [Field F] (f : K₀ →+* F)

theorem integral_model : IsIntegral (model f) := by
  have : GeometricallyIntegral (proj f) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (toBase f) Gr.groundMap).flip
      Gr.geometric_ground
  exact GeometricallyIntegral.isIntegral_of_subsingleton (proj f)

attribute [local instance] integral_model
local instance noeth_model : AlgebraicGeometry.IsNoetherian (model f) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (proj f)
  have := QuasiCompact.compactSpace_of_compactSpace (proj f)
  exact ⟨⟩

theorem split_uniform : UniformCovers (splitModel f) :=
  uniform_of_dimension_formula (Low.graded_of_finiteType (proj ((inclusion f).comp f)))

/-- b = 0 のとき第 2 因子のための直和因子を要しない。 -/
def Shape (a b : ℕ) : Prop :=
  (b = 0 ∧ a ≤ 7) ∨ (b = 1 ∧ 2 ≤ a ∧ a ≤ 5) ∨ (b = 2 ∧ 3 ≤ a ∧ a ≤ 4)

theorem shape_used (m L : ℕ) (r : Fin 3) (h : Used m L r) : Shape (m-L-r.val) r.val := by
  obtain ⟨i,rfl,rfl,hr⟩ := h
  have all : ∀ i : Fin 20, ∀ r : Fin 3, r ≤ (index i).2.2 →
      Shape ((index i).1-(index i).2.1-r.val) r.val := by
    unfold Shape
    decide
  exact all i r hr

variable (E : ℕ → AddMonoid.End (CH (splitModel f) 0))
    (rows : ∀ a b, Shape a b → Trial (split_uniform f) E a b)

def splitMoments : Moments (splitModel f) :=
  momentsOfBundles (split_uniform f) E fun m L r h => rows _ _ (shape_used m L r h)

/-- 法 8 での読み取り。異なる行の値も含めて整数上の三角行列の逆を使う。 -/
theorem split_read (i j : Fin 20) :
    read (splitMoments f E rows).tests i (reduce 8 (column (split_uniform f) E j)) =
      if i = j then 1 else 0 :=
  read_col (splitMoments f E rows).tests i j

#print axioms splitMoments
#print axioms split_read
end H4.Work.T09.Direct
end
