import H4EulerPointRay

/-! # 射影束の座標から普遍部分束への所属を復元する -/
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

open H4.Stacks433.Homogeneous H4.Work.T04.Hyperplane H4.Work.T17
variable {T : Scheme.{0}} {F : Type} [Field F] {f : K₀ →+* F}
attribute [local instance] MvPolynomial.gradedAlgebra

theorem in_plane_chart (a : T ⟶ Ground.plane.closure) {j : Fin 16}
    (g : T ⟶ Spec (.of (Segre.RingAt K₀ j)))
    (eq : g ≫ₘ Segre.chart K₀ j = a ≫ₘ Ground.plane.homogeneous) :
    Contains (a ≫ₘ closure.f ≫ₘ Gr.groundPlane) (fun i => Segre.coord g i.succ) := by
  let U := patch Ground.plane.homogeneous j
  let u := Hyperplane.lift Ground.plane.homogeneous
    (show U ≤ patch Ground.plane.homogeneous j from le_rfl)
  have sub : Set.range a ⊆ Set.range U.ι := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨a x,⟨g x,congrArg (fun q : T ⟶ projectiveSpace K₀ 15 => q x) eq⟩⟩,rfl⟩
  let b := IsOpenImmersion.lift U.ι a sub
  have h : b ≫ₘ U.ι = a := IsOpenImmersion.lift_fac ..
  have d : g = b ≫ₘ u := by
    apply (cancel_mono (Segre.chart K₀ j)).mp
    rw [eq,Category.assoc,lift_chart,← Category.assoc b,h]
  have c : Contains (U.ι ≫ₘ closure.f ≫ₘ Gr.groundPlane) (fun i => Segre.coord u i.succ) :=
    Ground.plane.chart_vector U.ι u (lift_chart ..)
  intro Y v k y hy
  obtain ⟨t,ht⟩ := c (v ≫ₘ b) k y (by
    rw [Category.assoc,← Category.assoc b,h]; exact hy)
  refine ⟨t,?_⟩
  rw [d,← ht,Scheme.Hom.comp_appTop]
  funext i
  simp only [Function.comp_apply,Segre.coord_comp,CommRingCat.comp_apply]

theorem in_plane_ground (a : T ⟶ space.Y) (v : V → Γ(T,⊤)) {i : V} (unit : IsUnit (v i))
    (h : Homogeneous.Same (Homogeneous.row v) (Split.planeVector (a ≫ₘ Ground.plane.edge))) :
    Contains (a ≫ₘ space.f ≫ₘ Gr.groundPlane) v := by
  let A := a ≫ₘ Ground.plane.edge
  let u := A ≫ₘ Ground.plane.homogeneous
  have he : Homogeneous.Same (Homogeneous.row (fullRow v)) (std u) := by
    intro x
    obtain ⟨c,hc⟩ := h x
    refine ⟨c,?_⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      have e : std u 0 = 0 := (Ground.plane.at_infinity A).mpr ⟨a,rfl⟩
      rw [e,Pi.zero_apply,mul_zero]
      exact map_zero _
    | succ k =>
      have p := hc k
      rw [Split.planeVector,std_read] at p
      simpa only [Homogeneous.row,fullRow,Fin.cons_succ] using p
  let w := unit.unit
  let row' (j : Fin 16) := (w⁻¹).val * fullRow v j
  have coord : row' i.succ = 1 := by
    simp only [row',fullRow,Fin.cons_succ]
    exact w.inv_mul
  let g := Segre.make (u ≫ₘ projectiveMap K₀ 15) row' coord
  have ge : g ≫ₘ Segre.chart K₀ i.succ = u := by
    apply Homogeneous.hom_ext
    · rw [Category.assoc]; exact Segre.make_base ..
    apply (chart_row g).trans
    refine Homogeneous.Same.trans ?_ he
    intro x
    refine ⟨Units.map (T.presheaf.germ ⊤ x trivial).hom w⁻¹,fun j => ?_⟩
    rw [Homogeneous.row,show Segre.coord g j = row' j from Segre.coord_make ..]
    unfold row'
    rw [map_mul]
    rfl
  have m : Contains (A ≫ₘ closure.f ≫ₘ Gr.groundPlane) (fun i => Segre.coord g i.succ) :=
    in_plane_chart A g ge
  have wv : w.val • (fun j : V => Segre.coord g j.succ) = v := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,g,Segre.coord_make,row',fullRow,Fin.cons_succ,
      Units.mul_inv_cancel_left]
  rw [← wv]
  change w.val • _ ∈ sections _
  have m' : Contains (a ≫ₘ space.f ≫ₘ Gr.groundPlane) (fun i => Segre.coord g i.succ) := by
    unfold A at m
    rw [Category.assoc,← Category.assoc Ground.plane.edge] at m
    exact @m
  apply (sections (a ≫ₘ space.f ≫ₘ Gr.groundPlane)).smul_mem w.val
  exact @m'

#print axioms in_plane_ground

theorem in_plane_model (a : T ⟶ (bundle f).Y) (v : V → Γ(T,⊤)) {i : V}
    (unit : IsUnit (v i)) (h : Homogeneous.Same (Homogeneous.row v)
      (Split.planeVector (a ≫ₘ Split.project f))) :
    Contains ((a ≫ₘ (bundle f).f) ≫ₘ toGrass f) v := by
  have e : ((a ≫ₘ (bundle f).f) ≫ₘ toGrass f) =
      (a ≫ₘ Ground.top f) ≫ₘ space.f ≫ₘ Gr.groundPlane := by
    rw [toGrass,Category.assoc a,Category.assoc a,← Category.assoc (Ground.top f),
      (Ground.square f).w,Category.assoc]
  rw [e]
  apply in_plane_ground _ _ unit
  rw [Category.assoc]
  exact h

#print axioms in_plane_model

end H4.Stacks433.Two.Ground.PointCut
end
