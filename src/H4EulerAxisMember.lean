import H4EulerAxisSections
import H4CommonIncidence

/-!
# 直線の切断と平面への所属

任意の剰余体で Gr のチャートを選び、指定方向を含むことと
射影束にその直線を一意に持ち上げられることを照合する。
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

theorem out_gamma (x : K) : evalK K (gamma K x) = x :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of K)).inv_hom_id) _

theorem in_gamma (x : Γ(Spec (.of K),⊤)) : gamma K (evalK K x) = x :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of K)).hom_inv_id) _

theorem gamma_matrix (j : Gr.Index) (x : Spec (.of K) ⟶ Gr.chart) :
    (Work.T17.columns j x).map (gamma K) = Gr.frame j x := by
  ext i k
  exact in_gamma _

theorem membership (p : Spec (.of K) ⟶ Gr.scheme) (v : V → K) :
    Contains p (gamma K ∘ v) ↔ v ∈ Work.T17.space p := by
  obtain ⟨j,x,rfl⟩ := on_chart p
  rw [space_chart]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := h (𝟙 _) j x (Category.id_comp _)
    have a : gamma K ∘ v = Gr.frame j x *ᵥ w := by simpa [Function.comp_def] using hw
    refine ⟨evalK K ∘ w,?_⟩
    funext i
    rw [mulVecLin_apply,Work.T17.columns,← RingHom.map_mulVec,← a,Function.comp_apply,out_gamma]
  · rintro ⟨w,rfl⟩
    rw [mulVecLin_apply,show gamma K ∘ (Work.T17.columns j x *ᵥ w) =
      (Work.T17.columns j x).map (gamma K) *ᵥ (gamma K ∘ w) from funext
        (RingHom.map_mulVec (gamma K) _ _),gamma_matrix]
    exact Six.Local.contains_frame _ _ _

theorem pivot_ne (j : Gr.Index) (x : Spec (.of K) ⟶ Gr.chart) {v : V → K}
    (nv : v ≠ 0) (mem : v ∈ Work.T17.space (x ≫ₘ Gr.ι j)) :
    ∃ i : Col, v (j (.inl i)) ≠ 0 := by
  rw [space_chart] at mem
  obtain ⟨w,rfl⟩ := mem
  by_contra! h
  have : w = 0 := (recover j x w).symm.trans (funext h)
  exact nv (by rw [this,map_zero])

theorem ray_of_member (u : Spec (.of K) ⟶ model f) {v : V → K} (nv : v ≠ 0)
    (h : v ∈ Work.T17.space (u ≫ₘ toGrass f)) :
    ∃ t : Spec (.of K) ⟶ (bundle f).Y, t ≫ₘ (bundle f).f = u ∧ Represents t (gamma K ∘ v) := by
  obtain ⟨j,x,e⟩ := on_chart (u ≫ₘ toGrass f)
  rw [e] at h
  obtain ⟨i,hi⟩ := pivot_ne j x nv h
  exact ray_on_model u x e _ ((membership _ _).mpr h) (i:=i) ((isUnit_iff_ne_zero.mpr hi).map _)

theorem member_of_ray (t : Spec (.of K) ⟶ (bundle f).Y) {v : V → K} (nv : v ≠ 0)
    (h : Represents t (gamma K ∘ v)) :
    v ∈ Work.T17.space ((t ≫ₘ (bundle f).f) ≫ₘ toGrass f) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
  exact (membership _ v).mp (in_plane_model _ _ (i:=i) ((isUnit_iff_ne_zero.mpr hi).map _) h)

theorem in_locus (v : V → F) (x : model f) :
    x ∈ locus f v ↔ atResidue (Family.proj f) x ∘ v ∈
      Work.T17.space ((model f).fromSpecResidueField x ≫ₘ toGrass f) := by
  rw [locus,Set.mem_ofPred_eq,quotient_member,Category.assoc]


#print axioms membership
#print axioms ray_of_member
#print axioms member_of_ray
#print axioms in_locus

end H4.Stacks433.Two.Ground.AxisCut
end
