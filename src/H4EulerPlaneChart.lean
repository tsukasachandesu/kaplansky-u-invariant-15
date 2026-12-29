import H4EulerRays

/-! # 普遍六平面の射影閉包から無限遠を除いた開部分 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Diagonal
open H4.LM H4.Work.T04.Hyperplane H4.Work.T05 H4.Work.T05.Infinity
open H4.Work.T05.OnFiber H4.Work.T06
open H4.Stacks433.Two.Six.Local
namespace H4.Stacks433.EulerGeometry.Grass
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
attribute [local instance] Plane.noeth Plane.reduced
variable {K : Type} [Field K] (z : Plane K) {T : Scheme.{0}}

theorem open_plane : IsOpenImmersion z.affine := by
  have := Compactification.immersion _ _ _ z.square
  have : IsImmersion z.embed := IsImmersion.comp _ _
  have : QuasiCompact z.embed := inferInstance
  unfold Plane.affine
  infer_instance

theorem affine_base : z.affine ≫ₘ z.projective = z.π := by
  rw [Plane.affine,Plane.projective,← Category.assoc,Scheme.Hom.toImage_imageι,z.embed_fst]

theorem affine_coords : z.affine ≫ₘ z.homogeneous = z.pointAt ≫ₘ Box.ι K := by
  rw [Plane.affine,Plane.homogeneous,← Category.assoc,Scheme.Hom.toImage_imageι,z.embed_snd]

theorem has_affine (p : T ⟶ z.closure) [IsOpenImmersion p] (u : T ⟶ Box.C K)
    (e : u ≫ₘ Box.ι K = p ≫ₘ z.homogeneous) : ∃ v : T ⟶ z.X, v ≫ₘ z.affine = p := by
  have a : Contains (p ≫ₘ z.projective ≫ₘ z.ground) (fun m : V => Plane.here (j:=0) u m.succ) :=
    z.chart_vector (j:=0) p u e
  rw [← Category.assoc] at a
  obtain ⟨v,hv,w⟩ := z.vec_lift _ _ a
  refine ⟨v,z.proj_ext ?_ ?_⟩
  · rw [Category.assoc,affine_base,hv]
  rw [Category.assoc,affine_coords,← Category.assoc,← e]
  congr 1
  apply Segre.chart_ext (k:=K) (m:=15) (i:=0)
  · change v ≫ₘ z.pointAt ≫ₘ Box.ι K ≫ₘ projectiveMap K 15 =
      u ≫ₘ Box.ι K ≫ₘ projectiveMap K 15
    rw [z.point_base,← Category.assoc,hv,← Category.assoc u,e,Category.assoc p z.projective,Category.assoc p z.homogeneous,
      z.proj_base]
  intro j
  cases j using Fin.cases with
  | zero => rw [Segre.coord_self,Segre.coord_self]
  | succ j => exact (z.point_read v j).trans (congrFun w j)

theorem outside (y : z.closure) (hy : y ∉ Set.range z.affine) :
    y ∈ Set.range z.edge := by
  rw [← z.edge_support,nonvanishing]
  intro h
  let U := patch z.homogeneous 0
  let j := U.ι
  have sub : Set.range (j ≫ₘ z.homogeneous) ⊆ Set.range (Box.ι K) := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  obtain ⟨v,hv⟩ := has_affine z j (IsOpenImmersion.lift _ _ sub)
    (IsOpenImmersion.lift_fac _ _ sub)
  exact hy ⟨v ⟨y,h⟩,congrArg (fun f : U.toScheme ⟶ z.closure => f ⟨y,h⟩) hv⟩

#print axioms open_plane
#print axioms outside

end H4.Stacks433.EulerGeometry.Grass
end
