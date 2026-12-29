import H4EulerAxisMember

/-!
# 切断の零点と入射集合の一対一対応

各入射点の剰余体上で直線を持ち上げる。射影は剰余体の次数 1 を持ち、
入射集合の被約サイクルに余分な次数を付けない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.AxisCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.Work.T17 H4.Orthogonal H4.Orthogonal.BigCell
open H4.Stacks433.Two.Ground.Split H4.Stacks433.Homogeneous
open PointCut H4.Stacks433.EulerGeometry.LocalCut
attribute [local instance] noethStage stageIntegral rootsChar
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}
variable (e : Adapted f)
open H4.LM.BaseChange
variable {K : Type} [Field K]

theorem axis_ne (b : F →+* K) : b ∘ direction e ≠ 0 := by
  intro h
  apply zero_ne e
  funext i
  exact b.injective ((congrFun h i).trans (map_zero b).symm)

theorem unique_zero {t u : Spec (.of K) ⟶ (bundle f).Y} (ht : t (ptOf K) ∈ zeroSet e)
    (hu : u (ptOf K) ∈ zeroSet e) (h : t ≫ₘ (bundle f).f = u ≫ₘ (bundle f).f) :
    t = u := by
  let b := (Spec.preimage (t ≫ₘ Split.scalar f)).hom
  have a : t ≫ₘ Split.scalar f = spec b := (Spec.map_preimage _).symm
  have c : u ≫ₘ Split.scalar f = spec b := by
    rw [← a,Split.scalar,← Category.assoc,← Category.assoc,h]
  exact same_ray h (((field_zero e _ a).mp ht).symm.trans ((field_zero e _ c).mp hu))

theorem residue_base (x : model f) :
    (model f).fromSpecResidueField x ≫ₘ Family.proj f = spec (atResidue (Family.proj f) x) :=
  (Spec.map_preimage _).symm

theorem lift_point {x : model f} (hx : x ∈ locus f (direction e)) :
    ∃ t : Spec ((model f).residueField x) ⟶ (bundle f).Y,
      t ≫ₘ (bundle f).f = (model f).fromSpecResidueField x ∧
      t (ptOf _) ∈ zeroSet e := by
  obtain ⟨t,h,r⟩ := ray_of_member _ (axis_ne e _) ((in_locus _ x).mp hx)
  have a : t ≫ₘ Split.scalar f = spec (atResidue (Family.proj f) x) := by
    rw [Split.scalar,← Category.assoc,h,residue_base]
  exact ⟨t,h,(field_zero e _ a).mpr r⟩

theorem projects {y : (bundle f).Y} (hy : y ∈ zeroSet e) :
    (bundle f).f y ∈ locus f (direction e) := by
  let π := (bundle f).f
  let i := (π.residueFieldMap y).hom
  let t := (bundle f).Y.fromSpecResidueField y
  let b := atResidue (Family.proj f) (π y)
  have hy' : t (ptOf _) ∈ zeroSet e := by rw [show t (ptOf _) = y from Scheme.fromSpecResidueField_apply ..]; exact hy
  have s : spec i ≫ₘ (model f).fromSpecResidueField (π y) = t ≫ₘ π :=
    π.SpecMap_residueFieldMap_fromSpecResidueField y
  have e₀ : t ≫ₘ Split.scalar f = spec (i.comp b) := by
    change t ≫ₘ π ≫ₘ Family.proj f = Spec.map (CommRingCat.ofHom b ≫ₘ CommRingCat.ofHom i)
    rw [← Category.assoc,← s,Category.assoc,residue_base,Spec.map_comp]

  have m := member_of_ray t (axis_ne e _) ((field_zero e t e₀).mp hy')
  rw [in_locus,← CommonField.space_map i,← Category.assoc,s]
  exact m

theorem lifted_point {x : model f} {y : (bundle f).Y} (hy : y ∈ zeroSet e)
    (e₀ : (bundle f).f y = x) {t : Spec ((model f).residueField x) ⟶ (bundle f).Y}
    (h : t ≫ₘ (bundle f).f = (model f).fromSpecResidueField x)
    (ht : t (ptOf _) ∈ zeroSet e) : t (ptOf _) = y := by
  subst x
  let g := Spec.map ((bundle f).f.residueFieldMap y)
  have a : (g ≫ₘ t) (ptOf _) = t (ptOf _) := congrArg t (Subsingleton.elim _ _)
  have w := unique_zero e (t:=g ≫ₘ t) (u:=(bundle f).Y.fromSpecResidueField y)
    (by erw [a]; exact ht) (by erw [Scheme.fromSpecResidueField_apply]; exact hy)
    (by rw [Category.assoc,h]; exact (bundle f).f.SpecMap_residueFieldMap_fromSpecResidueField y)
  rw [← a,w,Scheme.fromSpecResidueField_apply]

theorem bijection : Set.BijOn (bundle f).f (zeroSet e) (locus f (direction e)) := by
  refine ⟨fun _ => projects e,?_,?_⟩
  · intro y hy z hz eq
    obtain ⟨t,h,ht⟩ := lift_point e (projects e hz)
    exact (lifted_point e hy eq h ht).symm.trans (lifted_point e hz rfl h ht)
  intro x hx
  obtain ⟨t,h,ht⟩ := lift_point e hx
  refine ⟨_,ht,?_⟩
  rw [← Scheme.Hom.comp_apply,h,Scheme.fromSpecResidueField_apply]

theorem degree_one (y : (bundle f).Y) (hy : y ∈ zeroSet e) :
    Cycles.residueDegree (bundle f).f y = 1 := by
  obtain ⟨t,h,ht⟩ := lift_point e (projects e hy)
  have eq := section_degree _ t h (ptOf _)
  rwa [lifted_point e hy rfl h ht] at eq

#print axioms projects
#print axioms bijection
#print axioms degree_one

end H4.Stacks433.Two.Ground.AxisCut
end
