import H4DeformResidual

/-! # Locating the residual divisors over the input divisor -/
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka Desingularization.Blowup
open H4.LM H4.LM.LogModel H4.Generic.Cycles H4.Stacks433
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

/-- Outside the current boundary, the composite is locally an open immersion.
The initial boundary is allowed to be nonempty. -/
theorem open_off_boundary {q : X ⟶ Spec (.of k)} [Smooth q] [QuasiCompact q]
    {I : X.IdealSheafData} {E : List X.IdealSheafData} (s : MarkedSeq q I E)
    (i : ℕ) (hi : i ≤ s.length) (x : s.obj i)
    (off : ∀ D ∈ s.boundary i, x ∉ D.support) :
    ∃ U : (s.obj i).Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ₘ s.structMap i) := by
  have := isNoetherian_of_locallyOfFiniteType q
  induction i with
  | zero =>
    rw [BlowupSeq.structMap_zero]
    exact ⟨⊤,trivial,inferInstance⟩
  | succ i ih =>
    let g := s.blowupMap i
    have := s.isNoetherian_obj (i+1) hi
    rw [s.boundary_succ_eq i hi] at off
    have hx : g x ∉ (s.center i).support := fun h =>
      off (s.exceptional i) (List.mem_append.mpr (.inr (List.mem_singleton_self _)))
        (Scheme.IdealSheafData.mem_support_comap.mpr h)
    obtain ⟨U,hu,ho⟩ := ih (Nat.le_of_succ_le hi) (g x) (by
      intro D hd hD
      apply off (strictTransform g (s.center i) D)
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨D,hd,rfl⟩)))
      change x ∈ ((strictTransform g (s.center i) D).support : Set _)
      rw [support_strictTransform]
      exact subset_closure (Set.mem_preimage.mpr ⟨hD,hx⟩))
    let V : (s.obj i).Opens := U ⊓ (s.center i).support.compl
    have hl : Set.range V.ι ⊆ Set.range U.ι := by
      rw [V.range_ι,U.range_ι]; exact fun _ h => h.1
    have hv : IsOpenImmersion (V.ι ≫ₘ s.structMap i) := by
      rw [← IsOpenImmersion.lift_fac U.ι V.ι hl,Category.assoc]
      infer_instance
    have hb := (s.isBlowup_blowupMap i hi).restrict V
    have htop : (s.center i).comap V.ι = ⊤ :=
      comap_eq_top_of_notMem_support _ _ (fun y => y.2.2)
    rw [htop] at hb
    have : IsIso (g ∣_ V) := hb.isIso_of_top
    refine ⟨g ⁻¹ᵁ V,⟨hu,hx⟩,?_⟩
    rw [BlowupSeq.structMap_succ,← Category.assoc,← morphismRestrict_ι,Category.assoc]
    infer_instance

variable (V : Source p) {I : V.Y.IdealSheafData} {E : List V.Y.IdealSheafData}
  (s : MarkedSeq (V.f ≫ₘ p) I E)

/-- The whole centre factors scheme-theoretically through the input subscheme. -/
theorem center_lift (i : Fin s.length) :
    ∃ r : (s.center i.val).subscheme ⟶ I.subscheme,
      r ≫ₘ I.subschemeι = (s.center i.val).subschemeι ≫ₘ s.structMap i.val := by
  obtain ⟨D,he,_⟩ := total_factor V s i.val i.isLt.le
  have hk : I.subschemeι.ker ≤ ((s.center i.val).subschemeι ≫ₘ s.structMap i.val).ker := by
    rw [I.ker_subschemeι,Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le,
      Scheme.IdealSheafData.ker_subschemeι,he]
    exact (Scheme.IdealSheafData.mul_le_left _ _).trans (s.ideal_vanishes i.val i.isLt)
  exact ⟨_,IsClosedImmersion.lift_fac _ _ hk⟩

private theorem local_image {Z W : Scheme.{0}} (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (t : W ⟶ Spec (.of k)) [LocallyOfFiniteType t] (a : Z ⟶ X) [IsClosedImmersion a]
    (f : X ⟶ W) (x : Z) (U : X.Opens) (h : a x ∈ U) [IsOpenImmersion (U.ι ≫ₘ f)] :
    Order.height ((a ≫ₘ f) x) = Order.height x ∧ Function.Bijective ((a ≫ₘ f).residueFieldMap x).hom := by
  let y : U := ⟨a x,h⟩
  constructor
  · exact (Low.height_open t (U.ι ≫ₘ f) y).trans
      ((Low.height_open q U.ι y).symm.trans (height_closed a x).symm)
  · have h₁ : IsIso ((U.ι ≫ₘ f).residueFieldMap y) := inferInstance
    have h₂ : IsIso (f.residueFieldMap (a x)) :=
      IsIso.of_isIso_fac_right (Scheme.residueFieldMap_comp U.ι f y).symm
    rw [Scheme.residueFieldMap_comp]
    have ha : Function.Bijective (a.residueFieldMap x).hom := by
      refine ⟨(a.residueFieldMap x).hom.injective, ?_⟩
      intro b
      obtain ⟨z,rfl⟩ := Z.residue_surjective _ b
      obtain ⟨v,rfl⟩ := a.stalkMap_surjective _ z
      exact ⟨X.residue _ v, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.residue_residueFieldMap a x)) v⟩
    exact ha.comp (ConcreteCategory.bijective_of_isIso (f.residueFieldMap (a x)))

variable (hn : NonzeroOnComponents I) (L : PrimeLists V s hn)

theorem residual_origin (i : Fin s.length) (e : StepPrime V s hn i)
    (he : e ∈ residual V s hn L i) :
    let j := e.c.i ≫ₘ s.blowupMap i.val
    let x := genericPoint e.c.D.Y
    IsClosedImmersion j ∧ ∃ r : e.c.D.Y ⟶ I.subscheme,
      r ≫ₘ I.subschemeι = j ≫ₘ s.structMap i.val ∧
      ((∃ D ∈ s.boundary i.val, j x ∈ D.support) ∨
        (Order.height (r x) = Order.height x ∧ Function.Bijective (r.residueFieldMap x).hom)) := by
  classical
  intro j x
  have h := of_decide_eq_true (List.mem_filter.mp he).2
  obtain ⟨b,ho,hc,hb⟩ := h
  change b ≫ₘ (s.center i.val).subschemeι = j at hb
  have hj : IsClosedImmersion j := by rw [← hb]; infer_instance
  obtain ⟨t,ht⟩ := center_lift V s i
  let r := b ≫ₘ t
  have hr : r ≫ₘ I.subschemeι = j ≫ₘ s.structMap i.val := by
    unfold r
    rw [Category.assoc,ht,← Category.assoc,hb]
  refine ⟨hj,r,hr,?_⟩
  by_cases h : ∃ D ∈ s.boundary i.val, j x ∈ D.support
  · exact .inl h
  right
  obtain ⟨U,hx,hu⟩ := open_off_boundary s i.val i.isLt.le (j x)
    (fun D hd hm => h ⟨D,hd,hm⟩)
  have sm : Smooth (s.structMap i.val ≫ₘ V.f ≫ₘ p) := s.smooth_structMapOver _ i.isLt.le
  obtain ⟨hd,hi⟩ := local_image (s.structMap i.val ≫ₘ V.f ≫ₘ p) (V.f ≫ₘ p) j (s.structMap i.val) x U hx
  rw [← hr,Scheme.Hom.comp_apply,← height_closed] at hd
  rw [← hr,Scheme.residueFieldMap_comp] at hi
  exact ⟨hd,(r.residueFieldMap x).hom.injective,Function.Surjective.of_comp
    (g := (I.subschemeι.residueFieldMap (r x)).hom) hi.surjective⟩

variable [IsIntegral I.subscheme]

/-- Away from the old boundary a surviving divisor is birational to the input.
No dimension hypothesis on the input subscheme is needed. -/
theorem residual_birational
    (i : Fin s.length) (e : StepPrime V s hn i) (he : e ∈ residual V s hn L i) :
    let j := e.c.i ≫ₘ s.blowupMap i.val
    let x := genericPoint e.c.D.Y
    (∃ D ∈ s.boundary i.val, j x ∈ D.support) ∨
      ∃ r : e.c.D.Y ⟶ I.subscheme, r ≫ₘ I.subschemeι = j ≫ₘ s.structMap i.val ∧
        r (genericPoint e.c.D.Y) = genericPoint I.subscheme ∧
        Function.Bijective (r.residueFieldMap (genericPoint e.c.D.Y)).hom := by
  intro j x
  obtain ⟨_,r,hr,h|⟨hgt,hb⟩⟩ := residual_origin V s hn L i e he
  · exact .inl h
  refine .inr ⟨r,hr,?_,hb⟩
  by_contra hne
  let η := genericPoint I.subscheme
  have lt : r x < η := ⟨genericPoint_specializes _,fun h =>
    hne (Specializes.antisymm h (genericPoint_specializes _)).eq⟩
  have small : I.subschemeι η ≠ genericPoint V.Y := by
    intro eq
    have hη : I.subschemeι η ∈ (I.support : Set V.Y) := by
      rw [← I.range_subschemeι]; exact Set.mem_range_self _
    rw [eq] at hη
    apply hn Set.univ (by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
    exact fun z _ => (genericPoint_specializes z).mem_closed I.support.isClosed hη
  have lt' : I.subschemeι η < genericPoint V.Y := ⟨genericPoint_specializes _,fun h =>
    small (Specializes.antisymm h (genericPoint_specializes _)).eq⟩
  have h1 := Order.height_strictMono lt (by
    rw [hgt]; exact lt_top_iff_ne_top.mpr e.c.D.finiteDim)
  have h2 := Order.height_strictMono lt' ((Order.height_mono lt'.le).trans_lt
    (lt_top_iff_ne_top.mpr V.finiteDim))
  rw [← height_closed] at h2
  rw [hgt] at h1
  have h3 := e.c.codim
  rw [level_dim] at h3
  have hη := ENat.natCast_toNat (ne_top_of_lt h2)
  rw [← ENat.natCast_toNat e.c.D.finiteDim,← hη] at h1
  rw [← ENat.natCast_toNat V.finiteDim,← hη] at h2
  have d1 : e.c.D.dim < (Order.height η).toNat := by exact_mod_cast h1
  have d2 : (Order.height η).toNat < V.dim := by exact_mod_cast h2
  omega

#check @residual_birational
#print axioms open_off_boundary
#print axioms center_lift
#print axioms residual_origin
#print axioms residual_birational
end H4.LM.Corrected.Pencil.Deformation
