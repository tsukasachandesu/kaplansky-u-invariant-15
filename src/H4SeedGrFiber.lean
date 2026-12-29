import H4SeedGrAtlas
import H4SeedGeometricFrame
import H4SeedGenericPoints

/-!
# 具体的な Gr(6,15) 上の入射束の一般ファイバーは空でない

幾何点を標準開集合に持ち上げ、パラメータ射とのファイバー積に送る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Kap15
namespace H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles.Diagonal H4.LM.Segre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

abbrev π := atlas.parameters structureMap
abbrev fiber := pullback Symmetric.eta π

theorem geometricPoint (K : Type) [Field K] [IsAlgClosed K] (f : Symmetric.F →+* K) :
    ∃ z : Spec (.of K) ⟶ fiber, (z ≫ pullback.fst _ _) = Spec.map (CommRingCat.ofHom f) := by
  let Y := Spec (.of K)
  let a : Y ⟶ Spec (.of Symmetric.F) := Spec.map (CommRingCat.ofHom f)
  let u : K →+* Γ(Y, ⊤) := H4.LM.Segre.read (𝟙 Y)
  have ra : H4.LM.Segre.read a = u.comp f := by
    ext t
    rw [← Category.id_comp a]
    exact read_spec (𝟙 Y) f t
  obtain ⟨e,X,hX⟩ := geometric_graph f
  let x := vector (a ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ Symmetric.F))) (X.map u)
  obtain ⟨i,v,hv⟩ := exists_chart e x
  have he : (atlas.plane i).i.map v.appTop.hom = ((graph X).submatrix e.symm id).map u := by
    rw [hv,frame_eq]
    unfold x
    rw [coords_vector]
    have b : (graph X).map u = graph (X.map u) := by simp [graph,fromRows_map]
    rw [← b]; rfl
  have pt := atlas.generic_chart structureMap a i v
  obtain ⟨z,⟨_,hz⟩,_⟩ := pt.mp (by
    rw [he,ra]
    have h := congrArg (fun M : Matrix U U K => M.map u) hX
    change (((Symmetric.T.map f * (graph X).submatrix e.symm id)ᵀ *
      diagonal (f.comp Symmetric.embed ∘ coeff₀) * (Symmetric.T.map f *
      (graph X).submatrix e.symm id)).map u) = (0 : Matrix U U K).map u at h
    rw [Matrix.map_mul,Matrix.map_mul,transpose_map,Matrix.map_mul,Matrix.map_zero _ (map_zero _)] at h
    have hd : (diagonal (f.comp Symmetric.embed ∘ coeff₀)).map u =
        diagonal ((u.comp f).comp Symmetric.embed ∘ coeff₀) := by
      ext j k
      by_cases w : j = k <;> simp [w]
    rw [hd] at h
    exact h)
  refine ⟨pullback.lift a (z ≫ atlas.chart i) ?_,pullback.lift_fst ..⟩
  rw [Category.assoc]
  exact hz.symm

instance nonemptyFiber : Nonempty fiber := by
  let K := AlgebraicClosure Symmetric.F
  obtain ⟨z,_⟩ := geometricPoint K (algebraMap Symmetric.F K)
  exact ⟨z (genericPoint (Spec (.of K)))⟩

#print axioms geometricPoint
#print axioms nonemptyFiber
end H4.Generic.IncidenceChart.Gr
end
