import H4LinesProduct
import H4SeedMinor

/-! # 六直線の独立な開部分と従属する境界 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

open Matrix Module H4.Generic.Cycles.Diagonal
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev Pivot := Fin 6 → Fin (14+1)
variable (A : Tuple 6) (p : Pivot)

def patch : A.Y.Opens := ⨅ i, (A.proj i) ⁻¹ᵁ (chart ℚ (p i)).opensRange

theorem mem_patch (x : A.Y) : x ∈ patch A p ↔
    ∀ i, A.proj i x ∈ Set.range (chart ℚ (p i)) := by
  change x ∈ (↑(patch A p) : Set A.Y) ↔ _
  rw [patch, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  rfl

theorem patches (x : A.Y) : ∃ p : Pivot, x ∈ patch A p := by
  choose p u hu using fun i => (ProjectiveBaseChange.chartOpenCover ℚ 14).exists_eq (A.proj i x)
  refine ⟨p,?_⟩
  rw [mem_patch]
  intro i
  exact ⟨u i,hu i⟩

abbrev U := (patch A p).toScheme
abbrev inc := (patch A p).ι

def entry (i : Fin 6) : U A p ⟶ Spec (.of (RingAt ℚ (p i))) :=
  IsOpenImmersion.lift (chart ℚ (p i)) (inc A p ≫ₘ A.proj i) (by
    rintro _ ⟨x,rfl⟩
    exact (mem_patch A p x.val).mp x.2 i)

theorem entry_eq (i : Fin 6) :
    entry A p i ≫ₘ chart ℚ (p i) = inc A p ≫ₘ A.proj i :=
  IsOpenImmersion.lift_fac ..

def matrix : Matrix (Fin 15) (Fin 6) Γ(U A p, ⊤) :=
  Matrix.of fun r i => coord (entry A p i) r

def columns (x : U A p) : Fin 6 → Fin 15 → (U A p).residueField x :=
  fun i r => (U A p).Γevaluation x (coord (entry A p i) r)

theorem normalized (x : U A p) (i : Fin 6) : columns A p x i (p i) = 1 := by
  simp [columns]

def minor (r : Pivot) := ((matrix A p).submatrix r id).det

def independent : A.Y.Opens := ⨆ p : Pivot, ⨆ r : Pivot,
  (((U A p).basicOpen (minor A p r)).ι ≫ₘ inc A p).opensRange

/-- 可逆な六行を選ぶ。H4SeedMinor.block_cover_of_fresh の行空間の証明を
    正規化済みの六列に適用する。 -/
theorem minor_of_independent (x : U A p)
    (h : LinearIndependent ((U A p).residueField x) (columns A p x)) :
    ∃ r : Pivot, x ∈ (U A p).basicOpen (minor A p r) := by
  let e := ((U A p).Γevaluation x).hom
  let M := (matrix A p).map e
  have li : LinearIndependent ((U A p).residueField x) M.col := h
  have dim : finrank ((U A p).residueField x)
      (Submodule.span ((U A p).residueField x) (Set.range M.row)) = 6 := by
    rw [← M.rank_eq_finrank_span_row,M.rank_eq_finrank_span_cols,finrank_span_eq_card li,
      Fintype.card_fin]
  have ex := Submodule.exists_fun_fin_finrank_span_eq ((U A p).residueField x) (Set.range M.row)
  rw [dim] at ex
  obtain ⟨v,hv,-,hl⟩ := ex
  choose r hr using hv
  refine ⟨r,((U A p).evaluation_ne_zero_iff_mem_basicOpen x
    (show x ∈ (⊤ : (U A p).Opens) from trivial) (minor A p r)).mp ?_⟩
  change e _ ≠ 0
  rw [minor, e.map_det]
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  have he : (e.mapMatrix ((matrix A p).submatrix r id)).row = v := funext hr
  rwa [he]

theorem outside (x : U A p) (hx : inc A p x ∉ independent A) :
    ¬LinearIndependent ((U A p).residueField x) (columns A p x) := by
  intro h
  obtain ⟨r,hr⟩ := minor_of_independent A p x h
  apply hx
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨p,TopologicalSpace.Opens.mem_iSup.mpr ⟨r,?_⟩⟩
  exact ⟨⟨x,hr⟩,rfl⟩

#check outside
#print axioms outside
end H4.Stacks433.EulerGeometry.Lines
end
