import H4SeedGrGround
import H4SplitFamily

/-! # OGr の各点における普遍商と全等方性
標準開の枠を剰余体で読み、交わり上では基底変換が像を保つことを使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Module Kap15
open H4.Generic.IncidenceChart H4.Orthogonal H4.Orthogonal.BigCell
open scoped TensorProduct
namespace H4.Work.T17
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
variable {K F : Type} [Field K] [Field F]

abbrev evalK (K : Type) [Field K] : Γ(Spec (.of K), ⊤) →+* K :=
  (Scheme.ΓSpecIso (.of K)).hom.hom

def columns (i : Gr.Index) (x : Spec (.of K) ⟶ Gr.chart) :=
  (Gr.frame i x).map (evalK K)

theorem on_chart (p : Spec (.of K) ⟶ Gr.scheme) :
    ∃ i, ∃ x : Spec (.of K) ⟶ Gr.chart, p = (x ≫ Gr.ι i) := by
  obtain ⟨i,y,h⟩ := Gr.data.ι_jointly_surjective (p (genericPoint (Spec (.of K))))
  have hr : Set.range p ⊆ Set.range (Gr.ι i) := by
    rintro _ ⟨u,rfl⟩
    rw [Subsingleton.elim u (genericPoint (Spec (.of K)))]
    exact ⟨y,h⟩
  exact ⟨i,IsOpenImmersion.lift _ p hr,(IsOpenImmersion.lift_fac ..).symm⟩


theorem recover (i : Gr.Index) (x : Spec (.of K) ⟶ Gr.chart) (u : U → K) :
    (fun j : U => ((columns i x).mulVecLin u) (i (.inl j))) = u := by
  have h : Gr.rows i (columns i x) = 1 := by
    change (Gr.rows i (Gr.frame i x)).map (evalK K) = _
    rw [Gr.rows_self]
    ext k l
    by_cases e : k = l <;> simp [Matrix.one_apply,e]
  change (Gr.rows i (columns i x)) *ᵥ u = u
  rw [h,one_mulVec]

theorem col_injective (i : Gr.Index) (x : Spec (.of K) ⟶ Gr.chart) :
    Function.Injective (columns i x).mulVecLin := by
  intro u v h
  rw [← recover i x u,← recover i x v,h]

private theorem inclusion {i j : Gr.Index} {x y : Spec (.of K) ⟶ Gr.chart}
    (h : Gr.Rel i x j y) :
    LinearMap.range (columns j y).mulVecLin ≤ LinearMap.range (columns i x).mulVecLin := by
  obtain ⟨r,_,hr⟩ := h
  rintro _ ⟨u,rfl⟩
  refine ⟨r.map (evalK K) *ᵥ u,?_⟩
  rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,columns,columns,hr,Matrix.map_mul]

def space (p : Spec (.of K) ⟶ Gr.scheme) : Submodule K (Vec K 15) :=
  LinearMap.range (columns (on_chart p).choose (on_chart p).choose_spec.choose).mulVecLin

theorem space_chart (i : Gr.Index) (x : Spec (.of K) ⟶ Gr.chart) :
    space (x ≫ Gr.ι i) = LinearMap.range (columns i x).mulVecLin := by
  have h := Gr.same_of_eq (on_chart (x ≫ Gr.ι i)).choose_spec.choose_spec
  exact le_antisymm (inclusion h) (inclusion h.symm)

def fieldPoint (p : Spec (.of K) ⟶ Gr.scheme) :
    Grassmannian K (Vec K 15) 9 where
  toSubmodule := space p
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq _ := by
    rw [rankAtStalk_eq_finrank_of_free]
    change finrank K (Vec K 15 ⧸ space p) = 9
    obtain ⟨i,x,rfl⟩ := on_chart p
    have h := (space (x ≫ Gr.ι i)).finrank_quotient_add_finrank
    rw [space_chart,LinearMap.finrank_range_of_inj (col_injective i x)] at h
    rw [space_chart]
    simp only [Vec,U,finrank_pi,Fintype.card_fin] at h ⊢
    omega

theorem diag_zero {A : Matrix V U K} {a : V → K}
    (h : Aᵀ * diagonal a * A = 0) (v : U → K) : Diag a (A *ᵥ v) = 0 := by
  have e : (A *ᵥ v) ⬝ᵥ diagonal a *ᵥ (A *ᵥ v) = 0 := by
    rw [← vecMul_transpose A v,← dotProduct_mulVec,vecMul_transpose,
      mulVec_mulVec,mulVec_mulVec,h,zero_mulVec,dotProduct_zero]
  simp only [Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul]
  rw [← e]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  rw [mulVec_diagonal]
  ring


theorem eval_form (f : K₀ →+* K) :
    (Gr.form (Spec.map (CommRingCat.ofHom f))).map (evalK K) = diagonal (coeff f) := by
  have h : (evalK K).comp (H4.LM.Segre.read (Spec.map (CommRingCat.ofHom f))) = f := by
    unfold evalK H4.LM.Segre.read
    rw [← Scheme.ΓSpecIso_inv_naturality,← CommRingCat.hom_comp,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  ext i j
  by_cases a : i = j
  · subst j
    rw [Gr.form,Matrix.map_apply,diagonal_apply_eq,diagonal_apply_eq]
    exact DFunLike.congr_fun h (coeff₀ i)
  · simp [Gr.form,a]

theorem space_isotropic (g : Spec (.of K) ⟶ Gr.ground) (f : K₀ →+* K)
    (hg : (g ≫ Gr.groundMap) = Spec.map (CommRingCat.ofHom f)) :
    ∀ v ∈ space (g ≫ Gr.groundPlane), Diag (coeff f) v = 0 := by
  obtain ⟨i,x,hx⟩ := on_chart (g ≫ Gr.groundPlane)
  have h := Gr.ground_valid g i x hx
  rw [← Gr.form_comp,hg] at h
  have b := congrArg (fun M : Matrix U U Γ(Spec (.of K), ⊤) => M.map (evalK K)) h
  rw [Matrix.map_mul,Matrix.map_mul,transpose_map,eval_form,Matrix.map_zero _ (map_zero _)] at b
  rw [hx,space_chart]
  rintro _ ⟨v,rfl⟩
  exact diag_zero b v

variable {Y : Scheme.{0}} (q : Y ⟶ Spec (.of F)) (g : Y ⟶ Gr.ground)

def quotientAt (y : Y) : QuotientAt q 5 15 y :=
  letI := (atResidue q y).toAlgebra
  (TensorProduct.piScalarRight F (Y.residueField y) (Y.residueField y) V).symm.moveGrass
    (fieldPoint ((Y.fromSpecResidueField y ≫ g) ≫ Gr.groundPlane))

theorem quotient_iso (f : K₀ →+* F)
    (hg : (g ≫ Gr.groundMap) = (q ≫ Spec.map (CommRingCat.ofHom f))) (y : Y) :
    inCoordinates (atResidue q y) (coeff f) (quotientAt q g y) := by
  let := (atResidue q y).toAlgebra
  have h : ((Y.fromSpecResidueField y ≫ g) ≫ Gr.groundMap) =
      Spec.map (CommRingCat.ofHom ((atResidue q y).comp f)) := by
    change _ = Spec.map (CommRingCat.ofHom f ≫ Spec.preimage (Y.fromSpecResidueField y ≫ q))
    rw [Spec.map_comp,Spec.map_preimage,Category.assoc,hg,Category.assoc]
  rintro _ ⟨v,hv,rfl⟩
  let e := TensorProduct.piScalarRight F (Y.residueField y) (Y.residueField y) V
  change Diag (atResidue q y ∘ coeff f) (e (e.symm v)) = 0
  rw [LinearEquiv.apply_symm_apply]
  exact space_isotropic _ _ h v hv

theorem quotient_member (z : V → F) (y : Y) :
    rationalMember (m:=5) (atResidue q y) (quotientAt q g y) z ↔
    (atResidue q y ∘ z) ∈ space ((Y.fromSpecResidueField y ≫ g) ≫ Gr.groundPlane) := by
  let := (atResidue q y).toAlgebra
  let e := TensorProduct.piScalarRight F (Y.residueField y) (Y.residueField y) V
  change (1 : Y.residueField y) ⊗ₜ[F] z ∈
    (space _).map e.symm.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_symm]
  have h : e ((1 : Y.residueField y) ⊗ₜ[F] z) = atResidue q y ∘ z := by
    ext j
    simp [e,Algebra.smul_def]
    rfl
  rw [h]

#print axioms quotient_member
#print axioms quotient_iso
end H4.Work.T17
end
