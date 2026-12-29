import H4EighthSlice

/-! # 入射と交点試験の第 8 列
主行だけで P⁵ を五回切る。他の余次元 8 の行は空集合で足りる。
入射の既約性、正則切断、2 倍公式を使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Kap15
open H4.LM (projectiveSpace projectiveMap Z)
open H4.LM.BaseChange H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Flag
open H4.Work.T04 H4.Work.T04.Hyperplane H4.Work.FlagProbe.Plane
open H4.Work.T09.Direct H4.Work.T10 H4.Work.T17 H4.Work.T05.Weight
namespace H4.CommonField.Eighth
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {τ : Symmetric.F →+* ℂ}
attribute [local instance] integral_model model_noetherian

abbrev grading (τ : Symmetric.F →+* ℂ) : UniformCovers (Target τ) :=
  uniform_of_dimension_formula (Low.graded_of_finiteType (Family.proj (root τ)))

variable {E : ℕ → AddMonoid.End (CH (Target τ) 0)} {a b : ℕ}
    (B : Trial (grading τ) E a b 7)

/-- 試験空間上の実際の射。平坦引き戻しの式をサイクル上で要求する。 -/
structure Motion where
  p : B.X ⟶ Target τ
  [flat : Flat p]
  pull : ∀ z : Z (Target τ), B.move (cl 0 z) = cl 0 (pullCycle p z)
attribute [instance] Motion.flat

def Motion.ofMoving {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y]
    (p : Y ⟶ Target τ) [Flat p] [LocallyOfFinitePresentation p] [GeometricallyIntegral p]
    (j : B.X ⟶ Y) [IsPreimmersion j] [Flat j] (eq : B.move = moving p j) : Motion B where
  p := j ≫ₘ p
  pull z := by
    rw [eq,← pull_comp]
    change cl 0 (Low.onOpen j (pullCycle p z)) = _
    apply congrArg (cl 0)
    ext w
    have h : fiberGeneric j w := fun _ _ e => j.isEmbedding.injective e
    rw [pull_value,if_pos h]
    rfl

variable {B} (m : Motion B) (v : V → ℂ)

theorem moved : B.move (incidence (root τ) v) =
    cl 0 (part 8 (components (m.p ⁻¹' locus (root τ) v))) := by
  have hc : IsClosed (locus (root τ) v) := closed_member _ _ _
  rw [incidence,m.pull,pull_part _ hc]

theorem homogeneous : incidence (root τ) v ∈ degree (Target τ) 0 8 :=
  ⟨_,part_homogeneous 8 _,rfl⟩

theorem missed (h : m.p ⁻¹' locus (root τ) v = ∅) (L : ℕ) :
    B.measure 8 L (incidence (root τ) v) = 0 := by
  have emp : components (∅ : Set B.X) = 0 := by
    ext x
    rw [components_value isClosed_empty,if_neg (fun e => e.1),Finsupp.zero_apply]
  unfold Trial.measure
  simp only [AddMonoidHom.comp_apply,project_on_degree _ _ _ (homogeneous v),↓reduceIte,
    moved m v,h,emp,map_zero]

variable {C : Trial (grading τ) E 7 0 7} (u : Motion C)

/-- 逆像集合を有理ファイバー中の一つの座標超平面として記述する。 -/
def Slice : Prop :=
  ∃ (s : Spec (.of C.k) ⟶ prod C.k 7 0) (j : projectiveSpace C.k 6 ⟶ C.X),
    s ≫ₘ baseP C.k 7 0 = 𝟙 _ ∧ IsPullback j (projectiveMap C.k 6) C.π s ∧
    first (C.line.pull j) 0 (qp C.k 6) = act C.k (bundle (𝟙 (projectiveSpace C.k 6))) ∧
    u.p ⁻¹' locus (root τ) v = Set.range (incl C.k 5 ≫ₘ j)

theorem hit (h : Slice v u) : C.measure 8 1 (incidence (root τ) v) = 1 := by
  obtain ⟨s,j,hs,sq,line,im⟩ := h
  have : IsClosedImmersion s := by
    have : IsClosedImmersion (s ≫ₘ baseP C.k 7 0) := by rw [hs]; infer_instance
    exact IsClosedImmersion.of_comp _ (baseP C.k 7 0)
  have : IsClosedImmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian C.π
  have hg : IsGenericPoint (j (edge C.k 5)) (u.p ⁻¹' locus (root τ) v) := by
    rw [im]
    let f := incl C.k 5 ≫ₘ j
    have he := (genericPoint_spec (projectiveSpace C.k 5)).image f.continuous
    rw [Set.image_univ,f.isClosedEmbedding.isClosed_range.closure_eq] at he
    exact he
  have e : C.move (incidence (root τ) v) = prime 0 (j (edge C.k 5)) := by
    rw [moved u v,components_of_generic hg,part_fix]
    · rfl
    · exact Low.single_hom (k:=8) (by simpa using edge_codim hs sq)
  obtain ⟨x,hx,hd⟩ := incidence_five C.k
  have d := residueDegree_comp j C.q x
  rw [residueDegree_one j,mul_one,Trial.q,← Category.assoc,sq.w,Category.assoc,
    hs,Category.comp_id,hd] at d
  have one : cycleDegree C.q C.descent (prime 0 (j x)) = 1 := by
    refine (cycleDegree_single C.q C.descent (j x) 1).trans ?_
    rw [← d,Nat.cast_one,mul_one]
  unfold Trial.measure
  simp only [AddMonoidHom.comp_apply,project_on_degree _ _ _ (homogeneous v),↓reduceIte,e]
  rw [← show closedPush j 0 (prime 0 (edge C.k 5)) = prime 0 (j (edge C.k 5)) from
    closedPush_single ..,through_closed C.k C.qp (qp C.k 6) j C.line,line,
    show 6-1 = (5 : ℕ) by decide,hx,
    show closedPush j 0 (prime 0 x) = prime 0 (j x) from closedPush_single ..,one]

#print axioms hit
#print axioms missed
end H4.CommonField.Eighth
end
