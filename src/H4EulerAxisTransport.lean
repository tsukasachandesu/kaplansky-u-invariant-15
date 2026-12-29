import H4EulerAxisMotion
import H4Work17EndpointLoss

/-!
# 商の係数拡大とチャート上の六列の比較

分裂後に選んだ方向が元の体で定義されるとは限らない。
直線で比較する前に、二通りに作った六平面自体を一致させる。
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
open H4.LM.BaseChange Module TensorProduct TensorProduct.AlgebraTensorModule
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1700000
variable {K L : Type} [Field K] [Field L] {n r : ℕ}

section
variable [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

theorem scalar_coordinates (x : K ⊗[F] Vec F n) :
    piScalarRight F L L (Fin n) (cancelBaseChange F K L L (Vec F n) (1 ⊗ₜ[K] x)) =
      algebraMap K L ∘ piScalarRight F K K (Fin n) x := by
  ext j
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [tmul_add,map_add,map_add,Pi.add_apply,hx,hy]
    simp
  | tmul a v => simp [Algebra.smul_def,← IsScalarTower.algebraMap_apply F K L]
end

theorem lift_member (ρ : F →+* K) (i : K →+* L) (P : Grassmannian K (Vec K n) r)
    {x : Vec K n} (h : x ∈ P.toSubmodule) :
    letI := ρ.toAlgebra
    i ∘ x ∈ (liftQuotient ρ i ((piScalarRight F K K (Fin n)).symm.moveGrass P)).toSubmodule := by
  let := ρ.toAlgebra
  let := (i.comp ρ).toAlgebra
  let g : K →ₐ[F] L := ⟨i,fun _ => rfl⟩
  let := g.toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  let e := piScalarRight F K K (Fin n)
  let N := e.symm.moveGrass P
  let A := piScalarRight F L L (Fin n)
  let B := cancelBaseChange F K L L (Vec F n)
  have mem : e.symm x ∈ N.toSubmodule := ⟨x,h,rfl⟩
  change i ∘ x ∈ (Grassmannian.map g N).toSubmodule.map A.toLinearMap
  refine ⟨B (1 ⊗ₜ[K] e.symm x),?_,?_⟩
  · change (AlgebraTensorModule.lTensor L L N.toSubmodule.mkQ)
      (B.symm (B (1 ⊗ₜ[K] e.symm x))) = 0
    rw [B.symm_apply_apply]
    change (1:L) ⊗ₜ[K] N.toSubmodule.mkQ (e.symm x) = 0
    have eq : N.toSubmodule.mkQ (e.symm x) = 0 := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact mem
    rw [eq,tmul_zero]
  · change A (B (1 ⊗ₜ[K] e.symm x)) = i ∘ x
    exact (scalar_coordinates (F:=F) (L:=L) (e.symm x)).trans
      (congrArg (fun v => i ∘ v) (e.apply_symm_apply x))

#print axioms lift_member

theorem compares (i : K →+* L) (p : Spec (.of K) ⟶ Gr.scheme)
    (P : Grassmannian L (Vec L 15) 9) (h : ∀ x ∈ Work.T17.space p, i ∘ x ∈ P.toSubmodule) :
    Work.T17.space (Spec.map (CommRingCat.ofHom i) ≫ₘ p) = P.toSubmodule := by
  apply Submodule.eq_of_le_of_finrank_eq
  · obtain ⟨j,x,rfl⟩ := on_chart p
    rw [← Category.assoc,space_chart]
    have c : Work.T17.columns j (Spec.map (CommRingCat.ofHom i) ≫ₘ x) =
        (Work.T17.columns j x).map i := by
      rw [Work.T17.columns,Gr.frame_comp,Work.T17.columns]
      ext a b
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom i))) (Gr.frame j x a b)
    rw [c]
    rintro _ ⟨w,rfl⟩
    rw [mulVecLin_apply,sum_cols]
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    apply h ((Work.T17.columns j x).col k)
    rw [space_chart]
    exact ⟨Pi.single k 1,by rw [mulVecLin_apply,mulVec_single_one]⟩
  · change finrank L ↥((fieldPoint (Spec.map (CommRingCat.ofHom i) ≫ₘ p)).toSubmodule) = _
    rw [Grassmannian.finrank_toSubmodule,Grassmannian.finrank_toSubmodule]

theorem quotient_space {Y : Scheme.{0}} (q : Y ⟶ Spec (.of F)) (g : Y ⟶ Gr.ground)
    (y : Y) (i : Y.residueField y →+* K) :
    (liftQuotient (atResidue q y) i (Work.T17.quotientAt q g y)).toSubmodule =
    Work.T17.space (Spec.map (CommRingCat.ofHom i) ≫ₘ
      ((Y.fromSpecResidueField y ≫ₘ g) ≫ₘ Gr.groundPlane)) := by
  symm
  refine compares i _ _ ?_
  intro x hx
  exact lift_member (atResidue q y) i (fieldPoint _) hx

#print axioms compares
#print axioms quotient_space

end H4.Stacks433.Two.Ground.AxisCut
end
