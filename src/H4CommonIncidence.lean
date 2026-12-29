import H4CommonRead
import H4CommonComponents
import H4Work17EndpointLoss

/-! # 入射サイクルを共通の模型に運ぶ

終端では、複素数体上の等方直線の入射に対する第 8 行の値の奇性だけを使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Kap15 Kaplansky
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Orthogonal H4.Orthogonal.BigCell
open H4.LM H4.LM.Truncated H4.LM.BaseChange H4.Initial
open H4.Work.T10 H4.Work.T10.Family H4.Work.T17 H4.Work.T09.Direct
namespace H4.CommonField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
variable {F E : Type} [Field F] [Field E]

private theorem in_space (i : Gr.Index) (x : Spec (.of F) ⟶ Gr.chart) (v : V → F) :
    v ∈ space (x ≫ Gr.ι i) ↔ columns i x *ᵥ (fun k => v (i (.inl k))) = v := by
  rw [space_chart]
  constructor
  · rintro ⟨u,rfl⟩
    rw [H4.Work.T17.recover]
    rfl
  · exact fun h => ⟨fun k => v (i (.inl k)),h⟩

theorem space_map (σ : F →+* E) (p : Spec (.of F) ⟶ Gr.scheme) (z : V → F) :
    σ ∘ z ∈ space (Spec.map (CommRingCat.ofHom σ) ≫ p) ↔ z ∈ space p := by
  obtain ⟨i,x,rfl⟩ := on_chart p
  rw [← Category.assoc,in_space,in_space]
  have hc : columns i (Spec.map (CommRingCat.ofHom σ) ≫ x) = (columns i x).map σ := by
    rw [columns,Gr.frame_comp,columns]
    ext j k
    exact DFunLike.congr_fun (congrArg (fun f => CommRingCat.Hom.hom f)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))) (Gr.frame i x j k)
  rw [hc]
  change (columns i x).map σ *ᵥ (σ ∘ (fun k => z (i (.inl k)))) = _ ↔ _
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro j
  rw [← RingHom.map_mulVec,Function.comp_apply,σ.injective.eq_iff]

theorem locus_map (f : K₀ →+* F) (σ : F →+* E) (z : V → F) :
    modelMap f σ rfl ⁻¹' locus f z = locus (σ.comp f) (σ ∘ z) := by
  let p := modelMap f σ rfl
  ext y
  unfold locus
  rw [Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_ofPred_eq,quotient_member,quotient_member]
  have he : atResidue (proj (σ.comp f)) y ∘ (σ ∘ z) =
      (p.residueFieldMap y).hom ∘ (atResidue (proj f) (p y) ∘ z) :=
    funext fun i => (DFunLike.congr_fun (residue_square (map_proj f σ rfl) y) (z i)).symm
  rw [he,← space_map (p.residueFieldMap y).hom]
  have hp : (p ≫ groundProjection f) = groundProjection (σ.comp f) := map_forget f σ rfl
  have hr : (Spec.map (CommRingCat.ofHom (p.residueFieldMap y).hom) ≫
      (model f).fromSpecResidueField (p y)) = ((model (σ.comp f)).fromSpecResidueField y ≫ p) :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField p y
  rw [← Category.assoc _ _ Gr.groundPlane,← Category.assoc _ _ (groundProjection f),
    hr,Category.assoc _ p,hp]

attribute [local instance] noethStage

theorem incidence_map (f : K₀ →+* F) (σ : F →+* E) (z : V → F) :
    baseRes f σ 0 (incidence f z) = incidence (σ.comp f) (σ ∘ z) := by
  have : Flat (modelMap f σ rfl) :=
    MorphismProperty.of_isPullback (model_square f σ rfl).flip (Gr.fpqc_field σ).1.2
  have hc : IsClosed (locus f z) := closed_member _ _ _
  change cl 0 (pullCycle (modelMap f σ rfl) (part 8 (components (locus f z)))) = _
  rw [pull_part _ hc,locus_map]
  rfl

theorem toTarget_incidence {f : K₀ →+* F} {a : K₀ →+* ℂ} {σ : F →+* ℂ}
    (h : σ.comp f = a) (z : V → F) :
    toTarget h 8 (reduce 8 (incidence f z)) = reduce 8 (incidence a (σ ∘ z)) := by
  subst a
  change baseRes f σ 8 _ = _
  rw [baseRes8,mod8_reduce,incidence_map]

variable {τ : Symmetric.F →+* ℂ}
    (terms : ∀ {L : Type} [Field L] (g : K₀ →+* L), Terms (proj g))
    (b : Tests (Target τ))

def detects : Prop := ∀ v : V → ℂ, v ≠ 0 → Diag (coeff (root τ)) v = 0 →
  4 * H4.Work.T09.Direct.read b 8 (reduce 8 (incidence (root τ) v)) = 4

theorem aniso {f : K₀ →+* F} {σ : F →+* ℂ} (h : σ.comp f = root τ)
    (test : detects b) (good : Good (coords @terms b h)) : Aniso (coeff f) := by
  intro z hz
  by_contra hn
  have nz : σ ∘ z ≠ 0 := fun e => hn (funext fun i => σ.injective
    ((congrFun e i).trans (map_zero σ).symm))
  have iso : Diag (coeff (root τ)) (σ ∘ z) = 0 := by
    have he : coeff (root τ) = σ ∘ coeff f := by rw [← h]; rfl
    rw [he,extend_diag,show Diag (coeff f) z = 0 by
      simpa only [Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul,_root_.sq] using hz,map_zero]
  have : GeometricallyIntegral (proj f) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (toBase f) Gr.groundMap).flip Gr.geometric_ground
  have : IsIntegral (model f) := GeometricallyIntegral.isIntegral_of_subsingleton (proj f)
  have mem : reduce 8 (incidence f z) ∈ Corrected.chow (model f) 8 := by
    apply (Low.chow_eq (proj f) 8).ge
    exact ⟨_,part_homogeneous 8 (components (locus f z)),rfl⟩
  obtain ⟨x,hx⟩ := (reduction (terms f)).surjective (resolve f) 8 ⟨_,mem⟩
  change x.val.1 = reduce 8 (incidence f z) at hx
  let D := corrected (terms f)
  let w : D.M 2 := ⟨D.v (D.v x.val),D.v_mem 2 (D.v_mem 5 x.property)⟩
  have val : raw @terms b h ((identify (terms f)).symm w) = (0,0,4) := by
    change probe b (restrictAll (toTarget h 8) (timesV _ (timesV _ x.val))) = _
    rw [restrict_v,restrict_v,probe_square]
    change (0,0,4 * H4.Work.T09.Direct.read b 8 (toTarget h 8 x.val.1)) = _
    rw [hx,toTarget_incidence,test _ nz iso]
  apply no_point good
  refine ⟨(identify (terms f)).symm w,?_⟩
  rw [coords,val]
  exact decode_encode ⟨0,0,1⟩

#print axioms incidence_map
#print axioms aniso
end H4.CommonField
end
