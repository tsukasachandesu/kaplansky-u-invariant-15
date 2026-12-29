import H4SeedIncidenceRank
import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# Gr(6,15) 上の局所完全列から入射多様体を貼り合わせる

開集合の間で保存するのは部分束だけでよい。商の基底や分裂の一致は不要。
座標変換の射は 15×15 の対称行列を保存する唯一の射として定める。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
  OAI.NumberTheory.BirchSwinnertonDyer.Matrix
namespace H4.Generic.IncidenceChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

structure LocalPlane (X : Scheme.{0}) where
  i : Matrix V U Γ(X, ⊤)
  p : Matrix W V Γ(X, ⊤)
  split : Splitting i p

abbrev Space (X : Scheme.{0}) := 𝔸(Coord; X)
abbrev proj (X : Scheme.{0}) : Space X ⟶ X := 𝔸(Coord; X) ↘ X

namespace LocalPlane
variable {X Y T : Scheme.{0}} (a : LocalPlane X) (b : LocalPlane Y)

def Fits (u : T ⟶ X) (A : Matrix V V Γ(T, ⊤)) : Prop :=
  A.IsSymm ∧ (a.i.map u.appTop.hom)ᵀ * A * a.i.map u.appTop.hom = 0

def form (f : T ⟶ Space X) := (universalForm a.split).map f.appTop.hom

theorem form_comp {Z : Scheme.{0}} (g : Z ⟶ T) (f : T ⟶ Space X) :
    a.form (g ≫ f) = (a.form f).map g.appTop.hom := by
  rw [form,Scheme.Hom.comp_appTop]
  rfl

theorem fits (f : T ⟶ Space X) : a.Fits (f ≫ proj X) (a.form f) := by
  rw [form,pull_form a.split (f ≫ proj X) _ rfl]
  exact writeForm_mem _ _

theorem unique (u : T ⟶ X) (A : Matrix V V Γ(T, ⊤)) (h : a.Fits u A) :
    ∃! f : T ⟶ Space X, (f ≫ proj X) = u ∧ a.form f = A :=
  (represents_frame a.split u A).mp h

theorem ext {f g : T ⟶ Space X} (he : (f ≫ proj X) = (g ≫ proj X))
    (hf : a.form f = a.form g) : f = g :=
  (a.unique _ _ (a.fits g)).unique ⟨he,hf⟩ ⟨rfl,rfl⟩

/-- 同じ 6 平面を異なる二つの局所基底で表す。 -/
def SamePlane (v : X ⟶ Y) : Prop :=
  a.p * b.i.map v.appTop.hom = 0 ∧ b.p.map v.appTop.hom * a.i = 0

variable {a b} {v : X ⟶ Y} (w : a.SamePlane b v)
include w

theorem compare (u : T ⟶ X) (A : Matrix V V Γ(T, ⊤)) :
    a.Fits u A ↔ b.Fits (u ≫ v) A := by
  unfold Fits
  rw [Scheme.Hom.comp_appTop]
  refine and_congr_right fun hs => ?_
  let B : symm V Γ(T, ⊤) := ⟨A,hs⟩
  have iff (i : Matrix V U Γ(T, ⊤)) : B ∈ Fiber i ↔ iᵀ * A * i = 0 :=
    LinearMap.mem_ker.trans Subtype.ext_iff
  have eq := fiber_eq (a.split.map u.appTop.hom) ((b.split.map v.appTop.hom).map u.appTop.hom)
    (by rw [← Matrix.map_mul,w.1,Matrix.map_zero _ (map_zero _)])
    (by rw [← Matrix.map_mul,w.2,Matrix.map_zero _ (map_zero _)])
  rw [← iff,eq,iff]
  rfl

private theorem exists_map :
    ∃! f : Space X ⟶ Space Y, (f ≫ proj Y) = (proj X ≫ v) ∧
      b.form f = universalForm a.split := by
  apply b.unique
  apply (compare w _ _).mp
  exact (Presents.affine a.split).valid

def change := (exists_map w).choose

theorem change_proj : (change w ≫ proj Y) = (proj X ≫ v) :=
  (exists_map w).choose_spec.1.1

theorem change_form : b.form (change w) = universalForm a.split :=
  (exists_map w).choose_spec.1.2

theorem form_change (f : T ⟶ Space X) : b.form (f ≫ change w) = a.form f := by
  rw [form_comp,change_form]; rfl

private theorem lift (s : PullbackCone (proj Y) v) :
    ∃! f : s.pt ⟶ Space X, (f ≫ change w) = s.fst ∧ (f ≫ proj X) = s.snd := by
  have h : a.Fits s.snd (b.form s.fst) := (compare w _ _).mpr (by
    rw [← s.condition]; exact b.fits s.fst)
  obtain ⟨f,⟨hf,ha⟩,un⟩ := a.unique _ _ h
  refine ⟨f,⟨b.ext ?_ ?_,hf⟩,?_⟩
  · rw [Category.assoc,change_proj,← Category.assoc,hf,s.condition]
  · rw [form_change,ha]
  · rintro g ⟨hg,he⟩
    exact un g ⟨he,by rw [← hg,form_change]⟩

theorem square : IsPullback (change w) (proj X) (proj Y) v := by
  refine ⟨⟨change_proj w⟩,⟨PullbackCone.IsLimit.mk _ (fun s => (lift w s).choose)
    (fun s => (lift w s).choose_spec.1.1) (fun s => (lift w s).choose_spec.1.2) ?_⟩⟩
  exact fun s m h₁ h₂ => (lift w s).choose_spec.2 m ⟨h₁,h₂⟩
end LocalPlane

variable {G : Scheme.{0}} (𝒰 : G.OpenCover) [Category.{0} 𝒰.I₀] [𝒰.LocallyDirected]

structure Atlas where
  plane : ∀ i, LocalPlane (𝒰.X i)
  agree : ∀ {i j} (v : i ⟶ j), (plane i).SamePlane (plane j) (𝒰.trans v)

namespace Atlas
open LocalPlane
variable {𝒰} (a : Atlas 𝒰)

def diagram : 𝒰.I₀ ⥤ Scheme.{0} where
  obj i := Space (𝒰.X i)
  map v := change (a.agree v)
  map_id i := by
    apply (a.plane i).ext
    · rw [change_proj,𝒰.trans_id,Category.comp_id,Category.id_comp]
    · rw [change_form,form,Scheme.Hom.id_appTop]; rfl
  map_comp {i j k} v w := by
    apply (a.plane k).ext
    · rw [change_proj,𝒰.trans_comp,Category.assoc,change_proj,
        ← Category.assoc (change (a.agree v)),change_proj,Category.assoc]
    · rw [form_change,change_form,change_form]

def glue : Scheme.Cover.RelativeGluingData 𝒰 where
  functor := a.diagram
  natTrans := { app := fun i => proj (𝒰.X i), naturality := fun _ _ v => change_proj (a.agree v) }
  equifibered := fun _ _ v => square (a.agree v)

variable [Quiver.IsThin 𝒰.I₀]
abbrev total := a.glue.glued
abbrev bundle : a.total ⟶ G := a.glue.toBase
abbrev chart (i : 𝒰.I₀) : Space (𝒰.X i) ⟶ a.total := colimit.ι a.glue.functor i

theorem locally (i : 𝒰.I₀) :
    IsPullback (proj (𝒰.X i)) (a.chart i) (𝒰.f i) a.bundle :=
  a.glue.isPullback_natTrans_ι_toBase i

#print axioms locally
end Atlas
end H4.Generic.IncidenceChart
end
