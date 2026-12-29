import H4SeedGrProperties
import H4SeedGrassmann

/-!
# 普遍部分束の六枠を表す開集合

15 × 6 行列の可逆な六行小行列で被覆する。剰余体は開集合への
所属判定だけに使い、枠とグラフの同定は大域切断環で行う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
namespace H4.Work.T05
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {Y Z : Scheme.{0}}

abbrev Matrices := 𝔸(V × U; base)

def universal : Matrix V U Γ(Matrices, ⊤) :=
  Matrix.of fun i j => AffineSpace.coord base (i,j)

def values (x : Y ⟶ Matrices) := universal.map x.appTop.hom

theorem values_comp (v : Z ⟶ Y) (x : Y ⟶ Matrices) :
    values (v ≫ x) = (values x).map v.appTop.hom := by
  rw [values,Scheme.Hom.comp_appTop]; rfl

def minor (e : Index) : Matrices.Opens := Matrices.basicOpen (rows e universal).det
def full : Matrices.Opens := ⨆ e : Index, minor e
abbrev Stiefel := full.toScheme

theorem preimage_minor (e : Index) (x : Y ⟶ Matrices) :
    x ⁻¹ᵁ minor e = Y.basicOpen (rows e (values x)).det := by
  rw [minor,Scheme.Hom.preimage_basicOpen_top]
  change Y.basicOpen (x.appTop.hom _) = _
  rw [RingHom.map_det]; rfl

theorem rank_iff {K : Type} [Field K] (A : Matrix V U K) :
    A.rank = 6 ↔ ∃ e : Index, IsUnit (rows e A).det := by
  constructor
  · intro h
    obtain ⟨e,X,r,_,hr⟩ := pivot_graph A h
    have a : rows e (A*r) = 1 := by
      rw [← hr]
      ext i j
      change graph X (e.symm (e (.inl i))) j = _
      rw [e.symm_apply_apply]; rfl
    have b := congrArg Matrix.det a
    rw [rows_mul,det_mul,det_one] at b
    exact ⟨e,isUnit_of_mul_isUnit_left (b.symm ▸ isUnit_one)⟩
  · rintro ⟨e,h⟩
    have w := A.rank_submatrix_le (fun i : U => e (.inl i)) (id : U → U)
    change (rows e A).rank ≤ _ at w
    rw [rank_of_isUnit _ ((rows e A).isUnit_iff_isUnit_det.mpr h),Fintype.card_fin] at w
    exact le_antisymm (by simpa using A.rank_le_card_width) w

def Independent (A : Matrix V U Γ(Y, ⊤)) : Prop :=
  ∀ y : Y, (A.map (Y.Γevaluation y).hom).rank = 6

theorem full_iff (x : Y ⟶ Matrices) :
    Set.range x ⊆ Set.range full.ι ↔ Independent (values x) := by
  rw [Scheme.Opens.range_ι,Set.range_subset_iff,Independent]
  apply forall_congr'
  intro y
  change x y ∈ (⨆ e : Index, minor e) ↔ _
  rw [TopologicalSpace.Opens.mem_iSup,rank_iff]
  apply exists_congr
  intro e
  change y ∈ x ⁻¹ᵁ minor e ↔ IsUnit ((Y.Γevaluation y).hom.mapMatrix (rows e (values x))).det
  rw [preimage_minor,← RingHom.map_det,isUnit_iff_ne_zero]
  exact (Y.evaluation_ne_zero_iff_mem_basicOpen y (show y ∈ (⊤ : Y.Opens) from trivial) _).symm

theorem values_ext {x y : Y ⟶ Matrices} (h : values x = values y) : x = y := by
  apply AffineSpace.hom_ext
  · apply H4.LM.Segre.read_mono; exact Subsingleton.elim _ _
  · rintro ⟨i,j⟩
    exact congrArg (fun A : Matrix V U Γ(Y, ⊤) => A i j) h

/-- 任意の ℚ スキーム上で、全ての点で独立な六列と開集合への射は一対一。 -/
theorem points (b : Y ⟶ base) (A : Matrix V U Γ(Y, ⊤)) :
    Independent A ↔ ∃! f : Y ⟶ Stiefel, values (f ≫ full.ι) = A := by
  constructor
  · intro h
    let x := AffineSpace.homOfVector b (fun ij : V × U => A ij.1 ij.2)
    have hv : values x = A := by
      ext i j
      exact AffineSpace.homOfVector_appTop_coord b (fun ij : V × U => A ij.1 ij.2) (i,j)
    have hr := (full_iff x).mpr (hv.symm ▸ h)
    refine ⟨IsOpenImmersion.lift full.ι x hr,by dsimp only; rw [IsOpenImmersion.lift_fac,hv],?_⟩
    intro f hf
    apply (cancel_mono full.ι).mp
    rw [IsOpenImmersion.lift_fac]
    exact values_ext (hf.trans hv.symm)
  · rintro ⟨f,rfl,_⟩
    exact (full_iff _).mp (by rintro _ ⟨y,rfl⟩; exact ⟨f y,rfl⟩)

def iso90 : Matrices ≅ Spec (.of (MvPolynomial (Fin 90) ℚ)) :=
  let e := MvPolynomial.renameEquiv ℚ
    (Fintype.equivFinOfCardEq (show Fintype.card (V × U) = 90 by simp [V,U]))
  AffineSpace.SpecIso (V × U) (.of ℚ) ≪≫ (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).symm

def embed90 : Stiefel ⟶ Spec (.of (MvPolynomial (Fin 90) ℚ)) := full.ι ≫ iso90.hom
instance open_embed90 : IsOpenImmersion embed90 := by unfold embed90; infer_instance

open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Product
  H4.Generic.Cycles.Low H4.Generic.Cycles.Diagonal

theorem generation {c : Op scheme} {ρ : CH scheme 0 →+ CH Stiefel 0}
    (t : Frame.Tower (rankSix c) (rankSix c) ρ) (d : ℕ) :
    degree scheme 0 d ≤ words (quotientChern c) d :=
  frame_generation t embed90 d

#print axioms points
#print axioms generation
end H4.Work.T05
end
