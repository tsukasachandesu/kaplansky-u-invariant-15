import H4EulerSixChange
import H4EighthSplit
import H4SeedGrTaut

/-!
# 六平面の射影閉包における十五の斉次座標の二次式

一般の対称形式から対角形式へ基底を変え、射影閉包全体で
対角形式が消えることを超平面束の切断の局所方程式で表す。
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

open H4.Stacks433.Two.Six H4.Work.T04.Hyperplane
open H4.Stacks433.Homogeneous

section
variable {Y : Scheme.{0}}

theorem in_plane {g : Y ⟶ Gr.scheme} {D : Matrix V V Γ(Y, ⊤)}
    (h : Gr.orthogonal D g) {v : V → Γ(Y, ⊤)} (hv : Contains g v) :
    v ⬝ᵥ (D *ᵥ v) = 0 := by
  let c : Y.OpenCover.{0} := Gr.data.openCover.pullback₁ g
  apply Scheme.OpenCover.ext_elem _ _ c
  intro i
  let f := c.f i
  let a : c.X i ⟶ Gr.chart := pullback.snd g (Gr.ι i)
  have e : f ≫ₘ g = a ≫ₘ Gr.ι i := pullback.condition
  obtain ⟨t,ht⟩ := hv f i a e
  have iso := h f i a e
  let B := Gr.frame i a
  let F := f.appTop.hom
  change F (v ⬝ᵥ (D *ᵥ v)) = F 0
  have w : F ∘ (D *ᵥ v) = (D.map F) *ᵥ (F ∘ v) := funext (F.map_mulVec D v)
  rw [RingHom.map_dotProduct,w,ht,map_zero]
  change B *ᵥ t ⬝ᵥ _ = _
  calc
    _ = (t ᵥ* Bᵀ) ⬝ᵥ ((D.map F) *ᵥ (B *ᵥ t)) := by rw [vecMul_transpose]
    _ = 0 := by
      rw [← dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,iso,
        Matrix.zero_mulVec,dotProduct_zero]

theorem vector_equation (f : Y ⟶ Gr.fiber) {u : V → Γ(Y, ⊤)}
    (h : Contains (f ≫ₘ Gr.originalPlane) u) :
    let q := f ≫ₘ Gr.scalar
    let v := Gr.change q *ᵥ u
    ∑ j, Segre.read q (Symmetric.d j) * v j ^ 2 = 0 := by
  let q := f ≫ₘ Gr.scalar
  let v := Gr.change q *ᵥ u
  have orth : Gr.orthogonal (Gr.diag q) (f ≫ₘ Gr.diagonalPlane) :=
    (Gr.isotropic_iff q (Gr.moved f)).mp (by
      have a : Gr.atlas.Isotropic Gr.scalar Gr.originalPlane :=
        Gr.atlas.universal_isotropic Gr.structureMap
      intro W p i x e
      rw [show q = f ≫ₘ Gr.scalar from rfl,← Category.assoc]
      exact a (p ≫ₘ f) i x (by rw [Category.assoc]; exact e))
  have e : v ⬝ᵥ (Gr.diag q *ᵥ v) = 0 := in_plane orth (Gr.Moves.contains (Gr.moved f) h)
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro j _
  rw [Gr.diag,Matrix.mulVec_diagonal]
  change Segre.read q (Symmetric.d j) * v j ^ 2 = v j * (Segre.read q (Symmetric.d j) * v j)
  ring
end

abbrev cone := Two.Universal.fiberPlane
abbrev fieldMap₀ := π₀ ≫ₘ Gr.scalar

abbrev coord (j : V) : cone.O1.Section :=
  sectionAt cone.homogeneous j.succ

def turned (i : V) : cone.O1.Section :=
  weighted (Gr.change fieldMap₀ i) coord

theorem germ_on {Y : Scheme.{0}} (W : Y.Opens) (x : Y) (hx : x ∈ W)
    (a : Γ(Y,⊤)) :
    Y.presheaf.germ W x hx (W.topIso.hom (W.ι.appTop a)) =
      Y.presheaf.germ ⊤ x trivial a := by
  have r : W.topIso.hom (W.ι.appTop a) = Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a := by
    rw [Scheme.Opens.ι_appTop,Scheme.Opens.topIso_hom,← CommRingCat.comp_apply,← Functor.map_comp]
    rfl
  rw [r,TopCat.Presheaf.germ_res_apply]

theorem turned_equation (x : cone.closure) :
    ∑ j, cone.closure.presheaf.germ ⊤ x trivial (Segre.read fieldMap₀ (Symmetric.d j)) *
      (turned j).eqn x ^ 2 = 0 := by
  let f := cone.homogeneous
  let W := chartAt f x
  have hx : x ∈ W := (exists_chart f x).choose_spec
  let j := idx f x
  let h : W ≤ Hyperplane.patch f j := le_rfl
  let a := Hyperplane.lift f h
  let v : V → Γ(W,⊤) := fun k => Segre.coord a k.succ
  let F := (cone.closure.presheaf.germ W x hx).hom.comp W.topIso.hom.hom
  have same (z : Γ(cone.closure,⊤)) : F (W.ι.appTop.hom z) =
      cone.closure.presheaf.germ ⊤ x trivial z := germ_on W x hx z
  have b : Contains ((W.ι ≫ₘ π₀) ≫ₘ Gr.originalPlane) v := by
    rw [Category.assoc]
    exact cone.chart_vector W.ι a (Hyperplane.lift_chart f h)
  have e := vector_equation (W.ι ≫ₘ π₀) b
  dsimp only at e
  rw [Category.assoc,Gr.change_comp] at e
  have w := congrArg F e
  rw [map_sum,map_zero] at w
  refine Eq.trans ?_ w
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,Segre.read_comp W.ι fieldMap₀,same,turned,weighted_eqn]
  congr 2
  rw [Matrix.mulVec,dotProduct,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_mul,Matrix.map_apply,same]
  rfl

#print axioms vector_equation
#print axioms turned_equation

variable (τ : Symmetric.F →+* ℂ)
abbrev fieldτ := π τ ≫ₘ scalar τ
def atPoint (x : X τ) : ℂ →+* kappa x :=
  (IsLocalRing.residue _).comp (((X τ).presheaf.germ ⊤ x trivial).hom.comp
    (Segre.read (fieldτ τ)))

def residueAt (x : X τ) : LocalRing (up τ x) →+* kappa x :=
  (IsLocalRing.residue _).comp ((up τ).stalkMap x).hom

theorem scalar_value (x : X τ) (d : Symmetric.F) :
    residueAt τ x (cone.closure.presheaf.germ ⊤ (up τ x) trivial (Segre.read fieldMap₀ d)) =
      atPoint τ x (τ d) := by
  have e : up τ ≫ₘ fieldMap₀ = fieldτ τ ≫ₘ Spec.map (CommRingCat.ofHom τ) := (totalSquare τ).w
  have a : (up τ).appTop (Segre.read fieldMap₀ d) = Segre.read (fieldτ τ) (τ d) := by
    rw [← Segre.read_comp,e,Segre.read_spec]
  change IsLocalRing.residue _ (((up τ).stalkMap x).hom _) =
    IsLocalRing.residue _ ((X τ).presheaf.germ ⊤ x trivial (Segre.read (fieldτ τ) (τ d)))
  rw [← a]
  exact congrArg (IsLocalRing.residue _) ((up τ).germ_stalkMap_apply ⊤ x trivial _)

abbrev axes (i : V) : (line τ).Section := (turned i).pull (up τ)

theorem val_pull (x : X τ) (s : cone.O1.Section) :
    val (s.pull (up τ)) x = residueAt τ x (s.eqn (up τ x)) := by
  rw [val,Frames.Section.pull_eqn]
  rfl

theorem axes_equation (x : X τ) :
    ∑ i, atPoint τ x (τ (Symmetric.d i)) * val (axes τ i) x ^ 2 = 0 := by
  have e := congrArg (residueAt τ x) (turned_equation (up τ x))
  rw [map_zero,map_sum] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro i _
  rw [axes,val_pull,map_mul,map_pow,scalar_value]

#print axioms axes_equation

theorem axes_nonzero (x : X τ) (hx : val (w τ) x = 0) :
    ∃ i : V, val (axes τ i) x ≠ 0 := by
  let y := up τ x
  let F := (residueAt τ x).comp (cone.closure.presheaf.germ ⊤ y trivial).hom
  let A := F.mapMatrix (Gr.change fieldMap₀)
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    unfold A
    rw [← RingHom.map_det]
    exact (Gr.change_unit _).map F
  let v : V → kappa x := fun j => val ((coord j).pull (up τ)) x
  have eq (i : V) : val (axes τ i) x = (A *ᵥ v) i := by
    rw [axes,val_pull,turned,weighted_eqn,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    exact congrArg (F (Gr.change fieldMap₀ i j) * ·) (val_pull τ x (coord j)).symm
  by_contra! bad
  have z : v = 0 := Matrix.mulVec_injective_of_isUnit hA (by
    rw [Matrix.mulVec_zero]
    exact funext fun i => (eq i).symm.trans (bad i))
  obtain ⟨i,hi⟩ := (std_spans cone.homogeneous).base (up τ) x
  have u : val ((sectionAt cone.homogeneous i).pull (up τ)) x ≠ 0 :=
    (nz _ _).mpr (by rw [Frames.Section.pull_eqn]; exact hi)
  cases i using Fin.cases with
  | zero => exact u hx
  | succ i => exact u (congrFun z i)

#print axioms axes_nonzero

end H4.Stacks433.Eighth.ComplexModel
end
