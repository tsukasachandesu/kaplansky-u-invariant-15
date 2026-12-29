import H4Work05SpanShear

/-! # 無限遠を含めてベクトル束の開集合で覆う -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification.Chart
open H4.LM H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

local infixr:80 " ≫ₘ " => CategoryTheory.CategoryStruct.comp
attribute [local instance] MvPolynomial.gradedAlgebra
variable {i : I} {a : Level i.val} (z : StageOver a) {T S : Scheme.{0}} {l : Idx}

variable (k : V)

theorem local_chart (hi : i.val < 6) (p : T ⟶ closure z) [IsOpenImmersion p]
    (u : T ⟶ SpecAt k.succ) (e : u ≫ₘ incl k.succ = p ≫ₘ homogeneous z)
    (hu : IsUnit (here u 0 + 1)) :
    ∃ v : T ⟶ totalSpace i z, IsOpenImmersion v ∧ v ≫ₘ q i z = p ≫ₘ projective z ∧
      ∀ x : T, v x ∈ (totalSpace i z).basicOpen (den z k) → p x ∈ Set.range (affine z) := by
  let c := (hu.unit⁻¹).val
  have hc : (here u 0 + 1) * c = 1 := hu.unit.val_inv
  have hv : Contains ((p ≫ projective z) ≫ ground z) (c • tail u) := by
    rw [Category.assoc]
    change _ ∈ sections (p ≫ projective z ≫ ground z)
    exact (sections _).smul_mem _ (chart_vector z hi p u e)
  obtain ⟨v,b,h⟩ := vec_lift z _ _ hv
  have val (m : V) : v.appTop (value z m) = c * here u m.succ := by rw [valmap,h]; rfl
  have ev : v.appTop (value z k) = c := by
    rw [val,show here u k.succ = 1 from Segre.coord_self _,mul_one]
  have un : IsUnit (v.appTop (value z k)) := by rw [ev]; exact Units.isUnit _
  let j := IsOpenImmersion.lift (w z k) v (by
    rw [w,Scheme.Opens.range_ι]; rintro _ ⟨x,rfl⟩; exact in_basic v un x)
  have hj : j ≫ₘ w z k = v := IsOpenImmersion.lift_fac ..
  have ha : j.appTop (a0 z k) = here u 0 + 1 := by
    have q := congrArg (fun r => j.appTop r) (a0_mul z k)
    rw [map_mul,map_one,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,hj,ev] at q
    exact (show IsUnit c from Units.isUnit _).mul_left_inj.mp (q.trans hc.symm)
  have he : j ≫ₘ toChart z k = u := by
    apply Segre.chart_ext (m:=15) (k:=F) (i:=k.succ)
    · change (j ≫ toChart z k) ≫ₘ incl k.succ ≫ₘ projectiveMap F 15 =
        u ≫ₘ incl k.succ ≫ₘ projectiveMap F 15
      have hbase : toChart z k ≫ₘ incl k.succ ≫ₘ projectiveMap F 15 = (w z k ≫ q i z) ≫ₘ field i z :=
        Segre.make_base (m:=15) (i:=k.succ) _ (scaled z k) (scaled_self z k)
      rw [← Category.assoc u,e,Category.assoc p,proj_base,Category.assoc j (toChart z k),hbase,
        ← Category.assoc j,← Category.assoc j,hj,b,Category.assoc]
    · intro l
      cases l using Fin.cases with
      | zero => exact (pull_head z k j).trans (by rw [ha,add_sub_cancel_right])
      | succ m => exact (pull_tail z k j m).trans (by rw [ha,hj,val,← mul_assoc,hc,one_mul])
  obtain ⟨g,bg,hg⟩ := shear z k hi
  have := shear_mono z k g bg hg
  have eq : j ≫ₘ g = p := by
    apply proj_ext z
    · rw [Category.assoc,bg,← Category.assoc,hj,b]
    · rw [Category.assoc,hg,← Category.assoc,he,e]
  have pb : IsPullback (𝟙 T) j p g := .of_horiz_isIso_mono ⟨by rw [Category.id_comp,eq]⟩
  have : IsOpenImmersion j := MorphismProperty.of_isPullback pb inferInstance
  refine ⟨v,by rw [← hj]; infer_instance,b,?_⟩
  intro x hx
  apply affine_of_head z hi
  change x ∈ (p ≫ homogeneous z) ⁻¹ᵁ (incl 0).opensRange
  rw [← e]
  change x ∈ (u ≫ Segre.chart (m:=15) F k.succ) ⁻¹ᵁ (Segre.chart (m:=15) F 0).opensRange
  rw [Segre.chart_preimage]
  change x ∈ v ⁻¹ᵁ (totalSpace i z).basicOpen (den z k) at hx
  have ex : v.appTop (den z k) = c * here u 0 := by
    rw [den,map_sub,map_one,ev]
    linear_combination -hc
  rw [Scheme.preimage_basicOpen_top,ex,Scheme.basicOpen_mul] at hx
  exact hx.2

open H4.Work.T04.Hyperplane

theorem atlas (hi : i.val < 6) (x : closure z) :
    ∃ (T : Scheme.{0}) (p : T ⟶ closure z) (v : T ⟶ totalSpace i z) (k : V),
      IsOpenImmersion p ∧ IsOpenImmersion v ∧ x ∈ Set.range p ∧
      v ≫ₘ q i z = p ≫ₘ projective z ∧
      ∀ y : T, v y ∈ (totalSpace i z).basicOpen (den z k) → p y ∈ Set.range (affine z) := by
  by_cases hx : x ∈ Set.range (affine z)
  · exact ⟨_,affine z,𝟙 _,0,inferInstance,inferInstance,hx,
      by rw [Category.id_comp,over_stage],fun y _ => ⟨y,rfl⟩⟩
  obtain ⟨l,hl⟩ := exists_chart (homogeneous z) x
  cases l using Fin.cases with
  | zero => exact (hx (affine_of_head z hi x hl)).elim
  | succ k =>
    let U := H4.Work.T04.Hyperplane.patch (homogeneous z) k.succ
    let a : U.toScheme ⟶ SpecAt k.succ :=
      H4.Work.T04.Hyperplane.lift (homogeneous z) (i:=k.succ) le_rfl
    have ea : a ≫ₘ incl k.succ = U.ι ≫ₘ homogeneous z := lift_chart ..
    let t : U.toScheme := ⟨x,hl⟩
    have hn : t ∉ U.toScheme.basicOpen (here a 0) := by
      intro h
      apply hx
      apply affine_of_head z hi
      change t ∈ (U.ι ≫ homogeneous z) ⁻¹ᵁ (incl 0).opensRange
      rw [← ea]
      change t ∈ (a ≫ Segre.chart (m:=15) F k.succ) ⁻¹ᵁ (Segre.chart (m:=15) F 0).opensRange
      rw [Segre.chart_preimage]; exact h
    let Z := U.toScheme.basicOpen (here a 0 + 1)
    have ht : t ∈ Z := by
      rw [U.toScheme.mem_basicOpen (here a 0) t trivial] at hn
      unfold Z
      rw [U.toScheme.mem_basicOpen (U:=⊤) (here a 0 + 1) t trivial,map_add,map_one]
      apply Or.resolve_left (IsLocalRing.isUnit_or_isUnit_of_add_one
        (show - (U.toScheme.presheaf.germ ⊤ t trivial (here a 0)) +
          (U.toScheme.presheaf.germ ⊤ t trivial (here a 0) + 1) = 1 by ring))
      intro h
      exact hn (by simpa only [neg_neg] using h.neg)
    have hu : IsUnit (here (l:=k.succ) (Z.ι ≫ a) 0 + 1) := by
      have h := basic_unit (here a 0 + 1)
      rw [map_add,map_one] at h
      rw [here,Segre.coord_comp]; exact h
    obtain ⟨v,hv,b,h⟩ := local_chart z k hi (Z.ι ≫ U.ι) (Z.ι ≫ a)
      (by rw [Category.assoc,ea,Category.assoc Z.ι U.ι]) hu
    exact ⟨_,_,v,k,inferInstance,hv,⟨⟨t,ht⟩,rfl⟩,b,h⟩

#print axioms local_chart
#print axioms atlas

theorem flat (hi : i.val < 6) : Flat (projective z) := by
  choose T p v k hp hv hx e _ using atlas z hi
  let U : closure z → (closure z).Opens := fun x => (p x).opensRange
  have cover : ⨆ x, U x = ⊤ := by
    apply top_le_iff.mp
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx x⟩
  apply IsZariskiLocalAtSource.of_iSup_eq_top U cover
  intro x
  let m := IsOpenImmersion.lift (p x) (U x).ι (by rw [Scheme.Opens.range_ι]; exact le_rfl)
  have h : m ≫ₘ p x = (U x).ι := IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion m := by unfold m; infer_instance
  rw [← h,Category.assoc,← e]
  infer_instance

#print axioms flat

/-- どの体上でも、零ベクトルは 1 - vⱼ の零点を避ける。開集合の
    非空性から、同じことがベクトル束の一般点にも従う。 -/
theorem generic_den {K : Type} [Field K] {f : Spec (.of K) ⟶ z.Y}
    {B : Scheme.{0}} [IsIntegral B] {u : B ⟶ totalSpace i z} {s : B ⟶ Spec (.of K)}
    (b : IsPullback u s (q i z) f) (k : V) :
    u (genericPoint B) ∈ (totalSpace i z).basicOpen (den z k) := by
  obtain ⟨o,ho,eo⟩ := vec_lift z f 0 ((sections _).zero_mem)
  have he : o.appTop (den z k) = 1 := by rw [den,map_sub,map_one,valmap,eo]; simp
  let w := b.lift o (𝟙 _) (by rw [Category.id_comp,ho])
  have hw : w ≫ₘ u = o := b.lift_fst ..
  apply ((genericPoint_specializes (w (genericPoint _))).map u.continuous).mem_open
    ((totalSpace i z).basicOpen (den z k)).isOpen
  rw [← Scheme.Hom.comp_apply,hw]
  exact in_basic o (r:=den z k) (by rw [he]; exact isUnit_one) _

theorem integral (hi : i.val < 6) : GeometricallyIntegral (projective z) := by
  constructor
  intro K _ f Z j s pb
  let B := pullback (affine z) j
  let u := pullback.fst (affine z) j
  let l := pullback.snd (affine z) j
  have ba : IsPullback u l (affine z) j := .of_hasPullback _ _
  have b : IsPullback u (l ≫ s) (q i z) f := by
    rw [← over_stage]
    exact ba.paste_vert pb
  have hq := (rankTotal z hi).integral
  have : IsIntegral B := hq.geometrically_isIntegral f _ _ b
  have local_at (x : Z) : _root_.IsReduced (Z.presheaf.stalk x) ∧
      x ∈ _root_.closure (Set.range l) := by
    obtain ⟨T,p,v,k,hp,hv,⟨t,ht⟩,e,h⟩ := atlas z hi (j x)
    let a := pullback.fst p j
    let c := pullback.snd p j
    have ac : IsPullback a c p j := .of_hasPullback _ _
    obtain ⟨w,_,hw⟩ := Scheme.exists_preimage_of_isPullback ac t x ht
    have : Nonempty ↥(pullback p j : Scheme.{0}) := ⟨w⟩
    have outer := ac.paste_vert pb
    rw [← e] at outer
    obtain ⟨m,hm⟩ : ∃ m : pullback p j ⟶ B, IsPullback a m v u :=
      ⟨_,outer.of_bot' b⟩
    have : IsOpenImmersion m := MorphismProperty.of_isPullback hm inferInstance
    have := isIntegral_of_isOpenImmersion m
    constructor
    · rw [← hw]
      exact isReduced_of_injective (c.stalkMap w).hom (ConcreteCategory.bijective_of_isIso _).1
    · let y := genericPoint (pullback p j : Scheme.{0})
      have hy : v (a y) ∈ (totalSpace i z).basicOpen (den z k) := by
        rw [← Scheme.Hom.comp_apply,hm.w,Scheme.Hom.comp_apply]
        have : m y = genericPoint B := genericPoint_eq_of_isOpenImmersion m
        rw [this]; exact generic_den z b k
      obtain ⟨d,hd⟩ := h _ hy
      have he : p (a y) = j (c y) := by rw [← Scheme.Hom.comp_apply,ac.w]; rfl
      obtain ⟨b',_,hb'⟩ := Scheme.exists_preimage_of_isPullback ba d (c y) (hd.trans he)
      rw [← hw]
      exact ((genericPoint_specializes w).map c.continuous).mem_closed isClosed_closure
        (subset_closure ⟨b',hb'⟩)
  have : ∀ x : Z, _root_.IsReduced (Z.presheaf.stalk x) := fun x => (local_at x).1
  have := isReduced_of_isReduced_stalk Z
  have ir := ((IrreducibleSpace.isIrreducible_univ B).image l l.continuous.continuousOn).closure
  rw [Set.image_univ,Set.eq_univ_of_forall (fun x => (local_at x).2)] at ir
  have : IrreducibleSpace Z := (irreducibleSpace_def _).mpr ir
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

#print axioms integral
end H4.Work.T05.OnFiber.Compactification.Chart
end
