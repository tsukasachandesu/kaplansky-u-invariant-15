import H4SeedGrAction
import H4SeedGrFiber

/-!
# Gr 上での一般ファイバーの対角表示

全等方性は任意の局所枠で判定する。T で動かした平面について
対角形式の制限が消える条件と、元の入射条件を比較する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Kap15
namespace H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles.Diagonal H4.Work.T05
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {Y Z : Scheme.{0}} {g h : Y ⟶ scheme}

def orthogonal (D : Matrix V V Γ(Y, ⊤)) (g : Y ⟶ scheme) : Prop :=
  ∀ {Z : Scheme.{0}} (v : Z ⟶ Y) (e : Index) (x : Z ⟶ chart),
    (v ≫ g) = (x ≫ ι e) →
      (frame e x)ᵀ * D.map v.appTop.hom * frame e x = 0

private theorem zero_local (c : Y.OpenCover.{0}) (b : Y ⟶ base)
    (B : Matrix U U Γ(Y, ⊤)) (hz : ∀ i, B.map (c.f i).appTop.hom = 0) : B = 0 := by
  let v (A : Matrix U U Γ(Y, ⊤)) := AffineSpace.homOfVector b (fun ij : U × U => A ij.1 ij.2)
  have hv (A : Matrix U U Γ(Y, ⊤)) (i j : U) :
      (v A).appTop (AffineSpace.coord base (i,j)) = A i j :=
    AffineSpace.homOfVector_appTop_coord b (fun ij : U × U => A ij.1 ij.2) (i,j)
  have he : v B = v 0 := by
    apply c.hom_ext
    intro k
    apply AffineSpace.hom_ext
    · apply H4.LM.Segre.read_mono; exact Subsingleton.elim _ _
    · rintro ⟨i,j⟩
      rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply,CommRingCat.comp_apply,hv,hv]
      change (B.map (c.f k).appTop.hom) i j = (c.f k).appTop.hom 0
      rw [hz,map_zero]; rfl
  ext i j
  rw [← hv B,he,hv]

theorem orthogonal.on_basis {D : Matrix V V Γ(Y, ⊤)} (p : orthogonal D g)
    (v : Z ⟶ Y) (B : Matrix V U Γ(Z, ⊤)) (b : IsBasis (v ≫ g) B) :
    Bᵀ * D.map v.appTop.hom * B = 0 := by
  let c := data.openCover.pullback₁ (v ≫ g)
  apply zero_local c (v ≫ g ≫ structureMap)
  intro i
  let x : c.X i ⟶ chart := pullback.snd (v ≫ g) (ι i)
  have e : (c.f i ≫ v ≫ g) = (x ≫ ι i) := pullback.condition
  obtain ⟨r,_,hr⟩ := b (c.f i) i x e
  have a := p (c.f i ≫ v) i x (by rw [Category.assoc,e])
  rw [Scheme.Hom.comp_appTop] at a
  change (frame i x)ᵀ * (D.map v.appTop.hom).map (c.f i).appTop.hom * frame i x = 0 at a
  rw [Matrix.map_mul,Matrix.map_mul,transpose_map,hr,transpose_mul]
  simp only [Matrix.mul_assoc] at a ⊢
  rw [← Matrix.mul_assoc _ (frame i x) r,← Matrix.mul_assoc (frame i x)ᵀ _ r,a,Matrix.zero_mul,Matrix.mul_zero]

theorem orthogonal.move {A D : Matrix V V Γ(Y, ⊤)} (a : Moves A g h) :
    orthogonal D h → orthogonal (Aᵀ * D * A) g := by
  intro p Z v e x eq
  have z := p.on_basis v _ (a v e x eq)
  rw [transpose_mul] at z
  rw [Matrix.map_mul,Matrix.map_mul,transpose_map]
  simp only [Matrix.mul_assoc] at z ⊢
  exact z

theorem orthogonal_iff {A D : Matrix V V Γ(Y, ⊤)} (a : Moves A g h) (ha : IsUnit A.det) :
    orthogonal (Aᵀ * D * A) g ↔ orthogonal D h := by
  refine ⟨fun hg => ?_,orthogonal.move a⟩
  have p : orthogonal ((A⁻¹)ᵀ * (Aᵀ * D * A) * A⁻¹) h :=
    orthogonal.move (a.reverse _ (Matrix.nonsing_inv_mul A ha)) hg
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,
    Matrix.mul_nonsing_inv A ha,transpose_one,Matrix.one_mul,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv A ha,Matrix.mul_one] at p
  exact @p

variable (x : Y ⟶ Spec (.of Symmetric.F))
def change := Symmetric.T.map (H4.LM.Segre.read x)
def diag := diagonal ((H4.LM.Segre.read x).comp Symmetric.embed ∘ coeff₀)

theorem change_unit : IsUnit (change x).det := by
  change IsUnit ((H4.LM.Segre.read x).mapMatrix Symmetric.T).det
  rw [← RingHom.map_det]; exact Symmetric.upper.unit.map _

theorem change_comp (v : Z ⟶ Y) : change (v ≫ x) = (change x).map v.appTop.hom := by
  ext i j
  exact H4.LM.Segre.read_comp v x _

theorem diag_comp (v : Z ⟶ Y) : diag (v ≫ x) = (diag x).map v.appTop.hom := by
  ext i j
  by_cases eq : i = j
  · subst j
    rw [diag,diag,Matrix.map_apply,diagonal_apply_eq,diagonal_apply_eq]
    exact H4.LM.Segre.read_comp v x _
  · simp [diag,eq]

private theorem test (v : Z ⟶ Y) (B : Matrix V U Γ(Z, ⊤)) :
    Bᵀ * ((change x)ᵀ * diag x * change x).map v.appTop.hom * B =
      (change (v ≫ x) * B)ᵀ * diag (v ≫ x) * (change (v ≫ x) * B) := by
  rw [change_comp,diag_comp,transpose_mul,Matrix.map_mul,Matrix.map_mul,transpose_map]
  simp only [Matrix.mul_assoc]

theorem isotropic_iff (a : Moves (change x) g h) :
    atlas.Isotropic x g ↔ orthogonal (diag x) h := by
  rw [← orthogonal_iff a (change_unit x)]
  constructor
  · intro p Z v e u eq
    let O : chart.Opens := ⊤
    have r : Set.range u ⊆ Set.range O.ι := by rw [Scheme.Opens.range_ι]; exact Set.subset_univ _
    let w := IsOpenImmersion.lift O.ι u r
    let i : cover.I₀ := (e,O)
    have hw : (w ≫ part i) = u := IsOpenImmersion.lift_fac ..
    have hv : (v ≫ g) = (w ≫ cover.f i) := by
      change (v ≫ g) = (w ≫ part i ≫ ι e)
      rw [← Category.assoc,hw,eq]
    have z := p v i w hv
    rw [atlas_frame,← frame_comp,hw] at z
    rw [test]
    exact z
  · intro p Z v i u eq
    have h : (v ≫ g) = ((u ≫ part i) ≫ ι (perm i)) := by rw [Category.assoc]; exact eq
    have z := p v (perm i) (u ≫ part i) h
    rw [test] at z
    rw [atlas_frame,← frame_comp]
    exact z

#print axioms isotropic_iff

abbrev scalar : fiber ⟶ Spec (.of Symmetric.F) := pullback.fst _ _
abbrev originalPlane : fiber ⟶ scheme := pullback.snd _ _ ≫ atlas.bundle
/-- 忘却射を行列 T で動かす。 -/
def diagonalPlane : fiber ⟶ scheme :=
  (moves_exists (change scalar) (change_unit scalar) originalPlane).choose



theorem moved (f : Y ⟶ fiber) :
    Moves (change (f ≫ scalar)) (f ≫ originalPlane) (f ≫ diagonalPlane) := by
  have a : Moves (change scalar) originalPlane diagonalPlane :=
    (moves_exists (change scalar) (change_unit scalar) originalPlane).choose_spec.1
  rw [change_comp]
  intro T v i z eq
  exact fun {S} w j y e => a.comp f v i z eq w j y e

theorem diagonal_points (x : Y ⟶ Spec (.of Symmetric.F)) (v : Y ⟶ scheme) :
    orthogonal (diag x) v ↔
      ∃! f : Y ⟶ fiber, (f ≫ scalar) = x ∧ (f ≫ diagonalPlane) = v := by
  have hm (f : Y ⟶ fiber) (e : (f ≫ scalar) = x) :
      Moves (change x) (f ≫ originalPlane) (f ≫ diagonalPlane) := by
    rw [← e]; exact moved f
  constructor
  · intro hv
    obtain ⟨u,hu,un⟩ := moves_exists (change x)⁻¹
      ((change x).isUnit_nonsing_inv_det (change_unit x)) v
    have a : Moves (change x) u v :=
      hu.reverse _ (Matrix.mul_nonsing_inv _ (change_unit x))
    obtain ⟨f,⟨ef,hf⟩,uniq⟩ := (atlas.generic_points structureMap x u).mp
      ((isotropic_iff x a).mpr hv)
    change (f ≫ originalPlane) = u at hf
    refine ⟨f,⟨ef,?_⟩,?_⟩
    · have b : Moves (change x) (f ≫ originalPlane) (f ≫ diagonalPlane) := hm f ef
      rw [hf] at b
      exact b.unique a
    · rintro f' ⟨ef',hf'⟩
      have b : Moves (change x) (f' ≫ originalPlane) (f' ≫ diagonalPlane) := hm f' ef'
      rw [hf'] at b
      exact uniq f' ⟨ef',un _ (b.reverse _ (Matrix.nonsing_inv_mul _ (change_unit x)))⟩
  · rintro ⟨f,⟨ef,hf⟩,_⟩
    have b : Moves (change x) (f ≫ originalPlane) v := by rw [← hf]; exact hm f ef
    apply (isotropic_iff x b).mp
    have hz : atlas.Isotropic scalar originalPlane := atlas.universal_isotropic structureMap
    intro T w i y e
    rw [← ef,← Category.assoc]
    exact hz (w ≫ f) i y (by rw [Category.assoc]; exact e)

#check @diagonal_points
#print axioms diagonal_points
end H4.Generic.IncidenceChart.Gr
end
