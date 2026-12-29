/-
OpenAI math, Apache 2.0 (../Integration/LICENSE-Apache-2.0).
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Field/MatrixLargeMinors.lean
field_matrix_rank_le_iff_large_minor の逆向きを 15 × 6 に特殊化し、
正規化の異なる射影座標からの貼り合わせに使う。
-/
import H4LinesLocalization
import H4SeedGrAction

/-! # 独立な六直線の張る部分空間への射 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

open Matrix H4.Work.T05 H4.Generic.IncidenceChart

private theorem full_rank {K : Type} [Field K] (M : Matrix (Fin 15) (Fin 6) K)
    (r : Pivot) (h : (M.submatrix r id).det ≠ 0) : M.rank = 6 := by
  have hm : (M.submatrix r id).rank = 6 := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero h
  have hle := Matrix.rank_submatrix_le M r id
  rw [hm] at hle
  exact le_antisymm (by simpa using M.rank_le_card_width) hle

variable (A : Tuple 6)
abbrev ChartIndex := Pivot × Pivot
abbrev piece (a : ChartIndex) := ((U A a.1).basicOpen (minor A a.1 a.2)).ι ≫ₘ inc A a.1

def cover : (D A).OpenCover :=
  (D A).openCoverOfIsOpenCover (fun a : ChartIndex => (j A) ⁻¹ᵁ (piece A a).opensRange) (by
    apply top_unique
    intro x _
    have h : (j A) x ∈ independent A := x.2
    obtain ⟨p,hp⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    obtain ⟨r,hr⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(p,r),hr⟩)

abbrev leg (a : ChartIndex) := (cover A).f a

def onPatch (a : ChartIndex) : (cover A).X a ⟶ U A a.1 :=
  IsOpenImmersion.lift (inc A a.1) (leg A a ≫ₘ j A) (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,hz⟩ : (j A) (leg A a x) ∈ Set.range (piece A a) := x.2
    exact ⟨z.val,hz⟩)

theorem onPatch_eq (a : ChartIndex) :
    onPatch A a ≫ₘ inc A a.1 = leg A a ≫ₘ j A := IsOpenImmersion.lift_fac ..

def localMatrix (a : ChartIndex) := (matrix A a.1).map (onPatch A a).appTop.hom

theorem rank (a : ChartIndex) : Independent (localMatrix A a) := by
  intro x
  let t := (cover A).X a
  have h : onPatch A a x ∈ (U A a.1).basicOpen (minor A a.1 a.2) := by
    obtain ⟨z,hz⟩ : (j A) (leg A a x) ∈ Set.range (piece A a) := x.2
    have e : onPatch A a x = z.val := (inc A a.1).isEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply,onPatch_eq]; exact hz.symm)
    exact e.symm ▸ z.2
  have hx : x ∈ t.basicOpen ((onPatch A a).appTop (minor A a.1 a.2)) := by
    rw [← Scheme.preimage_basicOpen_top]
    exact h
  have hd := (t.evaluation_ne_zero_iff_mem_basicOpen x (show x ∈ (⊤ : t.Opens) from trivial)
    ((onPatch A a).appTop (minor A a.1 a.2))).mpr hx
  apply full_rank _ a.2
  change (t.Γevaluation x).hom ((onPatch A a).appTop.hom
    (((matrix A a.1).submatrix a.2 id).det)) ≠ 0 at hd
  rw [RingHom.map_det, RingHom.map_det] at hd
  exact hd

theorem local_plane (a : ChartIndex) :
    ∃! g : (cover A).X a ⟶ Gr.scheme, IsBasis g (localMatrix A a) :=
  (unique_plane (leg A a ≫ₘ baseD A) _).mp (rank A a)

def plane (a : ChartIndex) := (local_plane A a).choose

theorem basis (a : ChartIndex) : IsBasis (plane A a) (localMatrix A a) :=
  (local_plane A a).choose_spec.1

def normalizedAt {T : Scheme.{0}} {a : ChartIndex} (l : T ⟶ (cover A).X a) (i : Fin 6) :=
  l ≫ₘ onPatch A a ≫ₘ entry A a.1 i

theorem glue {T : Scheme.{0}} {a b : ChartIndex} (l : T ⟶ (cover A).X a)
    (r : T ⟶ (cover A).X b) (w : l ≫ₘ leg A a = r ≫ₘ leg A b) :
    l ≫ₘ plane A a = r ≫ₘ plane A b := by
  let c := fun i => coord (normalizedAt A l i) (b.1 i)
  have e (i : Fin 6) : normalizedAt A l i ≫ₘ chart ℚ (a.1 i) =
      normalizedAt A r i ≫ₘ chart ℚ (b.1 i) := by
    simp only [normalizedAt,Category.assoc,entry_eq]
    rw [← Category.assoc (onPatch A a), onPatch_eq, ← Category.assoc (onPatch A b),
      onPatch_eq, Category.assoc, Category.assoc, ← Category.assoc, w, Category.assoc]
  have hu : IsUnit (Matrix.diagonal c).det := by
    rw [det_diagonal]
    apply IsUnit.prod_univ_iff.mpr
    intro i
    exact IsUnit.of_mul_eq_one _ ((transition _ _ (e i) (a.1 i)).symm.trans (coord_self _))
  apply Gr.basis_unique (Gr.basis_comp (basis A a) l)
  have eq : (localMatrix A a).map l.appTop.hom =
      (localMatrix A b).map r.appTop.hom * Matrix.diagonal c := by
    ext t i
    rw [Matrix.mul_diagonal, mul_comm]
    have h := transition _ _ (e i) t
    simp only [normalizedAt,coord_comp] at h
    exact h
  rw [eq]
  intro T' v
  exact Gr.basis_mul (Gr.basis_comp (basis A b) r) (Matrix.diagonal c) hu v

def spanMap : D A ⟶ Gr.scheme := (cover A).glueMorphisms (plane A)
  (fun a b => glue A (a:=a) (b:=b) _ _ pullback.condition)

theorem span_leg (a : ChartIndex) : leg A a ≫ₘ spanMap A = plane A a :=
  Scheme.Cover.ι_glueMorphisms (cover A) _ _ a

theorem span_basis (a : ChartIndex) : IsBasis (leg A a ≫ₘ spanMap A) (localMatrix A a) := by
  rw [span_leg]
  exact basis A a

#check span_basis
#print axioms span_basis
end H4.Stacks433.EulerGeometry.Lines
end
