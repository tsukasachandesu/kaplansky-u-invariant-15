import H4SeedGrAtlas
import H4SeedGeometricFrame
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Gr(6,15) は有限型、Noether、整

Vandermonde の枠はすべての標準開集合に同時に属する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Matrix
namespace H4.Generic.IncidenceChart.Gr
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

instance finiteType : LocallyOfFiniteType structureMap := by
  apply IsZariskiLocalAtSource.of_openCover data.openCover
  intro i
  rw [structureMap,Scheme.Cover.ι_glueMorphisms]
  exact inferInstanceAs (LocallyOfFiniteType (𝔸(W × U; base) ↘ base))

instance noetherian : AlgebraicGeometry.IsNoetherian scheme := by
  let : Finite data.openCover.I₀ := inferInstanceAs (Finite Index)
  let : ∀ i, IsAffine (data.openCover.X i) := fun _ => inferInstanceAs (IsAffine chart)
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := data.openCover)).mpr
  intro i
  have := LocallyOfFiniteType.isLocallyNoetherian (𝔸(W × U; base) ↘ base)
  exact IsLocallyNoetherian.component_noetherian
    (X := chart) ⟨⊤,isAffineOpen_top _⟩

theorem common_point : ∃ p : scheme, ∀ i : Index, p ∈ (ι i).opensRange := by
  let B : Matrix V U ℚ := Matrix.of fun i j => (i.val : ℚ) ^ j.val
  have good (i : Index) : IsUnit (rows i B).det := by
    apply isUnit_iff_ne_zero.mpr
    change (vandermonde (fun j : U => ((i (.inl j)).val : ℚ))).det ≠ 0
    apply det_vandermonde_ne_zero_iff.mpr
    intro a b h
    exact Sum.inl.inj (i.injective (Fin.ext (Nat.cast_injective (R := ℚ) h)))
  let d : Index := finSumFinEquiv
  have hr : B.rank = 6 := by
    have h := B.rank_submatrix_le (fun i : U => d (.inl i)) (id : U → U)
    change (rows d B).rank ≤ _ at h
    rw [rank_of_isUnit _ ((rows d B).isUnit_iff_isUnit_det.mpr (good d)),Fintype.card_fin] at h
    exact le_antisymm (by simpa using B.rank_le_card_width) h
  obtain ⟨e,X,r,hu,h⟩ := pivot_graph B hr
  let f : ℚ →+* Γ(base, ⊤) := H4.LM.Segre.read (𝟙 base)
  let x := vector (𝟙 base) (X.map f)
  have a : frame e x = (B*r).map f := by
    rw [frame_eq,← h]
    unfold x
    rw [coords_vector]
    have w : (graph X).map f = graph (X.map f) := by simp [graph,fromRows_map]
    rw [← w]; rfl
  let y := genericPoint base
  refine ⟨(x ≫ ι e) y,fun i => ?_⟩
  have unit : IsUnit (rows i (frame e x)).det := by
    rw [a]
    change IsUnit (f.mapMatrix (rows i (B*r))).det
    rw [← f.map_det,rows_mul,Matrix.det_mul]
    exact ((good i).mul hu).map f
  obtain ⟨z,hz⟩ := change_basis i unit
  exact ⟨z y,by rw [eq_of_same hz]; rfl⟩

instance integral : IsIntegral scheme := by
  obtain ⟨p,hp⟩ := common_point
  have : Nonempty scheme := ⟨p⟩
  have h (i : data.openCover.I₀) : PreirreducibleSpace (data.openCover.f i).opensRange := by
    have w := (ι i).isOpenEmbedding.isEmbedding.toHomeomorph
    exact (w.irreducibleSpace_iff.mp (inferInstanceAs (IrreducibleSpace chart))).toPreirreducibleSpace
  have pre : PreirreducibleSpace scheme := by
    apply PreirreducibleSpace.of_isOpenCover _ data.openCover.isOpenCover_opensRange h
    intro i j _ hn
    exact (show p ∈ (⊥ : scheme.Opens) from hn.le_bot (show p ∈
      (ι i).opensRange ⊓ (ι j).opensRange from ⟨hp i,hp j⟩))
  have : IrreducibleSpace scheme := ⟨⟨p⟩⟩
  have : AlgebraicGeometry.IsReduced scheme :=
    (AlgebraicGeometry.IsReduced.iff_of_openCover scheme data.openCover).mpr
      (fun _ => inferInstanceAs (AlgebraicGeometry.IsReduced chart))
  exact isIntegral_of_irreducibleSpace_of_isReduced _

#print axioms integral
#print axioms noetherian
#print axioms finiteType
end H4.Generic.IncidenceChart.Gr
end
