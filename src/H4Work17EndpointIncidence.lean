import H4Work17EndpointPlanes

/-! # 固定した直線を含む平面の閉性

各標準開で、ベクトルの主行から復元した列の差を零とする。
拡大後の入射集合はこの閉集合の逆像である。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Module Kap15
open H4.Generic.IncidenceChart H4.Orthogonal H4.Orthogonal.BigCell H4.LM.Segre
namespace H4.Work.T17
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
variable {K F : Type} [Field K] [Field F] {Y Z : Scheme.{0}}

private theorem member_iff (i : Gr.Index) (x : Spec (.of K) ⟶ Gr.chart) (v : V → K) :
    v ∈ space (x ≫ Gr.ι i) ↔
      ∀ l, v l - (columns i x *ᵥ (fun k => v (i (.inl k)))) l = 0 := by
  rw [space_chart]
  constructor
  · rintro ⟨u,rfl⟩
    rw [recover]
    intro l
    exact sub_self _
  · intro h
    exact ⟨fun k => v (i (.inl k)),funext fun l => (sub_eq_zero.mp (h l)).symm⟩

private theorem open_test (v : Spec (.of K) ⟶ Z) (a : Γ(Z, ⊤)) :
    evalK K (v.appTop.hom a) = 0 ↔ v (genericPoint (Spec (.of K))) ∉ Z.basicOpen a := by
  change _ ↔ genericPoint (Spec (.of K)) ∉ v ⁻¹ᵁ Z.basicOpen a
  rw [Scheme.preimage_basicOpen_top,basicOpen_eq_of_affine',PrimeSpectrum.mem_basicOpen,not_not]
  have e (p : PrimeSpectrum K) : p.asIdeal = ⊥ := by
    rw [Subsingleton.elim p (⊥ : PrimeSpectrum K),PrimeSpectrum.asIdeal_bot]
  rw [e]
  rfl

variable (q : Y ⟶ Spec (.of F)) (g : Y ⟶ Gr.ground) (z : V → F)
    (j : Z ⟶ Y) [IsOpenImmersion j] (i : Gr.Index) (x : Z ⟶ Gr.chart)

def equation (l : V) : Γ(Z, ⊤) :=
  let a := read (j ≫ q) ∘ z
  a l - (Gr.frame i x *ᵥ (fun k => a (i (.inl k)))) l

theorem member_chart (hx : (j ≫ g ≫ Gr.groundPlane) = (x ≫ Gr.ι i)) (t : Z) :
    rationalMember (m:=5) (atResidue q (j t)) (quotientAt q g (j t)) z ↔
      ∀ l, t ∉ Z.basicOpen (equation q z j i x l) := by
  let K := Y.residueField (j t)
  let w := Y.fromSpecResidueField (j t)
  have hr : Set.range w ⊆ Set.range j := by
    rintro _ ⟨u,rfl⟩
    exact ⟨t,(Scheme.fromSpecResidueField_apply _ _).symm⟩
  let v : Spec (.of K) ⟶ Z := IsOpenImmersion.lift j w hr
  have hv : (v ≫ j) = w := IsOpenImmersion.lift_fac ..
  have ht : v (genericPoint (Spec (.of K))) = t := by
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hv]
    exact Scheme.fromSpecResidueField_apply _ _
  have hp : ((w ≫ g) ≫ Gr.groundPlane) = ((v ≫ x) ≫ Gr.ι i) := by
    rw [← hv,Category.assoc,Category.assoc,Category.assoc,hx]
  let r := (evalK K).comp v.appTop.hom
  have he : r.comp (read (j ≫ q)) = atResidue q (j t) := by
    have a : v.appTop.hom.comp (read (j ≫ q)) = read (w ≫ q) := by
      rw [← hv,Category.assoc]
      exact RingHom.ext fun c => (read_comp v (j ≫ q) c).symm
    change (evalK K).comp (v.appTop.hom.comp (read (j ≫ q))) = _
    rw [a]
    have hs : (w ≫ q) = Spec.map (CommRingCat.ofHom (atResidue q (j t))) :=
      (Spec.map_preimage (w ≫ q)).symm
    rw [hs]
    unfold evalK H4.LM.Segre.read
    rw [← Scheme.ΓSpecIso_inv_naturality,← CommRingCat.hom_comp,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  rw [quotient_member,hp,member_iff]
  apply forall_congr'
  intro l
  have e := open_test v (equation q z j i x l)
  rw [ht] at e
  rw [← e]
  have b : atResidue q (j t) ∘ z = r ∘ (read (j ≫ q) ∘ z) :=
    funext fun k => (DFunLike.congr_fun he (z k)).symm
  rw [b]
  change _ ↔ r (equation q z j i x l) = 0
  unfold equation
  rw [map_sub,RingHom.map_mulVec,columns,Gr.frame_comp]
  rfl


theorem closed_member : IsClosed {y | rationalMember (m:=5) (atResidue q y) (quotientAt q g y) z} := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro y hy
  let p := g ≫ Gr.groundPlane
  obtain ⟨d,u,hu⟩ := Gr.data.ι_jointly_surjective (p y)
  let A := p ⁻¹ᵁ (Gr.ι d).opensRange
  have h : Set.range (A.ι ≫ p) ⊆ Set.range (Gr.ι d) := by
    rintro _ ⟨v,rfl⟩
    exact v.property
  let a := IsOpenImmersion.lift (Gr.ι d) (A.ι ≫ p) h
  have ha : (A.ι ≫ g ≫ Gr.groundPlane) = (a ≫ Gr.ι d) :=
    (IsOpenImmersion.lift_fac _ _ h).symm
  let t : A.toScheme := ⟨y,u,hu⟩
  have m := mt (member_chart q g z A.ι d a ha t).mpr hy
  obtain ⟨l,hl⟩ := not_forall.mp m
  let B := A.toScheme.basicOpen (equation q z A.ι d a l)
  refine ⟨A.ι '' (B : Set A.toScheme),?_,A.ι.isOpenEmbedding.isOpenMap _ B.isOpen,
    ⟨t,not_not.mp hl,rfl⟩⟩
  rintro _ ⟨w,hw,rfl⟩ hm
  exact ((member_chart q g z A.ι d a ha w).mp hm l) hw

theorem closed_incidence {T : Scheme.{0}} {s : T ⟶ Y} {π : T ⟶ Spec (.of K)} {ι : F →+* K}
    (sq : (s ≫ q) = (π ≫ Spec.map (CommRingCat.ofHom ι))) {a : V → F}
    (iso : ∀ y, inCoordinates (atResidue q y) a (quotientAt q g y))
    (e : Frame (Diag (ι ∘ a)) 5) (axis : direction e = ι ∘ z) :
    IsClosed (splitFamily sq (quotientAt q g) iso e).incident := by
  rw [splitFamily_incidence sq (quotientAt q g) iso e axis]
  exact (closed_member q g z).preimage s.continuous

#print axioms closed_incidence
end H4.Work.T17
end
