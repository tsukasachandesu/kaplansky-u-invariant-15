import H4EulerPointBelongs
import H4EulerRayProduct

/-! # 同時に指定した六直線から反復ファイバー積への射 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.Homogeneous H4.Work.T17 H4.Stacks433.EulerGeometry.Rays
variable {T Z : Scheme.{0}} {F : Type} [Field F] {f : K₀ →+* F}
    {D : Source (Family.proj f)} {r : Col → (D.Y ⟶ (bundle f).Y)}

abbrev baseMap (D : Source (Family.proj f)) := D.f ≫ₘ Family.proj f
abbrev here (r : Col → (D.Y ⟶ (bundle f).Y)) (i : Col) := r i ≫ₘ Split.project f
abbrev vec (r : Col → (D.Y ⟶ (bundle f).Y)) (i : Col) :=
  Split.planeVector (here r i)

structure HasRows (r : Col → (D.Y ⟶ (bundle f).Y))
    (a : T ⟶ Spec (.of F)) (v : Col → V → Γ(T,⊤)) (t : T ⟶ D.Y) : Prop where
  fld : t ≫ₘ baseMap D = a
  rows : ∀ i, Homogeneous.Same (Homogeneous.row (v i)) (Homogeneous.read t (vec r i))

theorem read_vec (a : Z ⟶ T) (b : T ⟶ Ground.plane.closure) :
    Homogeneous.read a (Split.planeVector b) = Split.planeVector (a ≫ₘ b) := by
  funext j z
  exact congrFun (congrFun (Homogeneous.read_comp a b (std Ground.plane.homogeneous)).symm j.succ) z

theorem rows_at {a : T ⟶ Spec (.of F)} {v : Col → V → Γ(T,⊤)} {t : T ⟶ D.Y}
    (h : HasRows r a v t) (i : Col) :
    Homogeneous.Same (Homogeneous.row (v i)) (Split.planeVector ((t ≫ₘ r i) ≫ₘ Split.project f)) := by
  have e := h.rows i
  rw [vec,read_vec,here,← Category.assoc] at e
  exact e

theorem HasRows.pull {a : T ⟶ Spec (.of F)} {v : Col → V → Γ(T,⊤)} {t : T ⟶ D.Y}
    (h : HasRows r a v t) (g : Z ⟶ T) :
    HasRows r (g ≫ₘ a) (fun i => g.appTop.hom ∘ v i) (g ≫ₘ t) := by
  refine ⟨by rw [Category.assoc,h.fld],?_⟩
  intro i
  have e := (h.rows i).base g
  rw [Homogeneous.read_comp]
  have u : Homogeneous.row (g.appTop.hom ∘ v i) =
      Homogeneous.read g (Homogeneous.row (v i)) := by
    funext j z
    exact (read_global g (v i j) z).symm
  rw [u]
  exact e

variable (p : ProductOver (bundle f) D r)
include p

theorem product_point (a : T ⟶ Spec (.of F)) (v : Col → V → Γ(T,⊤))
    (h : IsUnit (Gr.rows pivot (matrixOf v)).det)
    (q : ∀ i j, ∑ k, Segre.read a (coeff f k) * v i k * v j k = 0)
    (u : ∀ i, IsUnit (v i (lo i))) :
    ∃ t : T ⟶ D.Y, HasRows r a v t := by
  obtain ⟨b,hb,x,hx,br⟩ := plane_point f a v h q
  choose g hg cg using fun i => ray_on_model (i:=i) b x hx (v i) (column_mem br i) (u i)
  obtain ⟨t,ht,et⟩ := p.build b g hg
  refine ⟨t,⟨?_,?_⟩⟩
  · rw [baseMap,← Category.assoc,ht,hb]
  intro i
  rw [vec,read_vec,here,← Category.assoc,et]
  exact cg i

theorem product_ext {a : T ⟶ Spec (.of F)} {v : Col → V → Γ(T,⊤)}
    (h : IsUnit (Gr.rows pivot (matrixOf v)).det)
    (u : ∀ i, IsUnit (v i (lo i))) {t w : T ⟶ D.Y}
    (ht : HasRows r a v t) (hw : HasRows r a v w) : t = w := by
  have mem {b : T ⟶ D.Y} (hb : HasRows r a v b) (i : Col) :
      Contains ((b ≫ₘ D.f) ≫ₘ toGrass f) (v i) := by
    rw [← p.base i,← Category.assoc]
    exact in_plane_model _ _ (u i) (rows_at hb i)
  have e : t ≫ₘ D.f = w ≫ₘ D.f := by
    apply same_plane f _ v h (mem ht) (mem hw)
    rw [Category.assoc,Category.assoc]
    exact ht.fld.trans hw.fld.symm
  apply p.ext _ _ e
  intro i
  apply same_ray _ ((rows_at ht i).symm.trans (rows_at hw i))
  rw [Category.assoc,Category.assoc,p.base,e]

#print axioms product_point
#print axioms product_ext

end H4.Stacks433.Two.Ground.PointCut
end
