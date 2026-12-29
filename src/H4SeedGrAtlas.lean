import H4SeedGrScheme
import Mathlib.AlgebraicGeometry.Cover.Directed

/-!
# 全標準開集合を含む Gr の有向開被覆と入射束

各座標の開部分集合を全て許す。包含射上での基底変換は
Gr の貼り合わせの pullback 性から従う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
namespace H4.Generic.IncidenceChart.Gr
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

def structureMap : scheme ⟶ base :=
  data.openCover.glueMorphisms (fun _ => toBase)
    (by intros; apply H4.LM.Segre.read_mono; exact Subsingleton.elim _ _)

def cover : scheme.OpenCover.{0} where
  I₀ := Index × chart.Opens
  X i := i.2.toScheme
  f i := i.2.ι ≫ ι i.1
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_,fun _ => inferInstance⟩
    obtain ⟨i,y,rfl⟩ := data.ι_jointly_surjective x
    exact ⟨(i,⊤),⟨y,trivial⟩,rfl⟩

instance instOrder : Preorder cover.I₀ :=
  Preorder.lift fun i => (cover.f i).opensRange

theorem basis :
    TopologicalSpace.Opens.IsBasis (Set.range fun i => (cover.f i).opensRange) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro O x hx
  obtain ⟨i,y,rfl⟩ := data.ι_jointly_surjective x
  let A := (ι i) ⁻¹ᵁ O
  refine ⟨_,⟨((i,A) : Index × chart.Opens),rfl⟩,⟨⟨y,hx⟩,rfl⟩,?_⟩
  change (A.ι ≫ ι i).opensRange ≤ O
  rw [Scheme.Hom.opensRange_comp,Scheme.Opens.opensRange_ι]
  exact (ι i).image_preimage_le O

instance directed : cover.LocallyDirected :=
  Scheme.Cover.LocallyDirected.ofIsBasisOpensRange (by intros; exact Iff.rfl) basis

def perm (i : cover.I₀) : Index := (show Index × chart.Opens from i).1
def part (i : cover.I₀) : cover.X i ⟶ chart := (show Index × chart.Opens from i).2.ι
def matrix (i : cover.I₀) : Matrix W U Γ(cover.X i, ⊤) := coords.map (part i).appTop.hom

theorem frame_part (i : cover.I₀) :
    (LocalPlane.ofGraph (perm i) (matrix i)).i = frame (perm i) (part i) := by
  rw [frame_eq]; rfl

theorem basis_change {i j : cover.I₀} (v : i ⟶ j) :
    ∃ r : Matrix U U Γ(cover.X i, ⊤), IsUnit r.det ∧
      (LocalPlane.ofGraph (perm j) (matrix j)).i.map (cover.trans v).appTop.hom =
        (LocalPlane.ofGraph (perm i) (matrix i)).i * r := by
  rw [frame_part,frame_part,← frame_comp]
  apply same_of_eq (x := part i) (y := cover.trans v ≫ part j)
  rw [Category.assoc]
  exact (cover.trans_map v).symm

def atlas : Atlas cover := Atlas.ofGraphs perm matrix basis_change

theorem atlas_frame (i : cover.I₀) : (atlas.plane i).i = frame (perm i) (part i) :=
  frame_part i

/-- 任意の置換の標準座標を被覆内で使用できる。 -/
theorem exists_chart (e : Index) {Y : Scheme.{0}} (x : Y ⟶ chart) :
    ∃ (i : cover.I₀) (u : Y ⟶ cover.X i),
      (atlas.plane i).i.map u.appTop.hom = frame e x := by
  let A : chart.Opens := ⊤
  have h : Set.range x ⊆ Set.range A.ι := by rw [Scheme.Opens.range_ι]; exact Set.subset_univ _
  let u := IsOpenImmersion.lift A.ι x h
  refine ⟨((e,A) : Index × chart.Opens),u,?_⟩
  rw [atlas_frame,← frame_comp]
  change frame e (u ≫ A.ι) = frame e x
  rw [IsOpenImmersion.lift_fac]

#print axioms atlas
#print axioms exists_chart
end H4.Generic.IncidenceChart.Gr
end
