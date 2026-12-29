import H4DeformVertical

/-! # Smooth intersections with an SNC centre and blowups on individual boundary components -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.LM.LogModel H4.Stacks433 H4.Work.T06 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y : Scheme.{0}} {q : X ⟶ Spec (.of k)}

theorem ker_inter (j : Y ⟶ X) [IsClosedImmersion j] (Z : X.IdealSheafData) :
    ((Z.comap j).subschemeι ≫ₘ j).ker = j.ker ⊔ Z := by
  let I := j.ker ⊔ Z
  apply le_antisymm
  · have hle : j.ker ≤ I.subschemeι.ker := by rw [I.ker_subschemeι]; exact le_sup_left
    let f := IsClosedImmersion.lift j I.subschemeι hle
    have hf : f ≫ₘ j = I.subschemeι := IsClosedImmersion.lift_fac _ _ _
    have hZ : (Z.comap j).subschemeι.ker ≤ f.ker := by
      rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.le_map_iff_comap_le,
        Scheme.IdealSheafData.map_ker, hf,I.ker_subschemeι]
      exact le_sup_right
    let e := IsClosedImmersion.lift (Z.comap j).subschemeι f hZ
    have h : e ≫ₘ (Z.comap j).subschemeι = f := IsClosedImmersion.lift_fac _ _ _
    change _ ≤ I
    rw [← I.ker_subschemeι,← hf,← h,Category.assoc]
    exact e.le_ker_comp _
  · refine sup_le ((Z.comap j).subschemeι.le_ker_comp j) ?_
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le,
      Scheme.IdealSheafData.ker_subschemeι]

/-- The scheme-theoretic intersection is cut out by the union of the coordinate sets. -/
theorem smooth_meet [Smooth q] {E : List X.IdealSheafData} {Z D : X.IdealSheafData}
    (h : HasSNCWith q Z E) (hD : D ∈ E) : Smooth ((D ⊔ Z).subschemeι ≫ₘ q) := by
  apply smooth_subschemeι_comp_of_chartAt
  intro x hx
  rw [Scheme.IdealSheafData.support_sup] at hx
  obtain ⟨U,hu,m,c,a,S,_,ha,hb,hz⟩ := h x hx.2
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hD
  cases he : a i with
  | none =>
    have hm : (⟨x,hu⟩ : U) ∈ (restrictIdeal E[i] U).support :=
      Scheme.IdealSheafData.mem_support_comap.mpr hx.1
    rw [ha i hi he,Scheme.IdealSheafData.support_top] at hm
    exact False.elim hm
  | some j =>
    refine ⟨U,hu,m,c,insert j S,?_⟩
    rw [restrictIdeal, Scheme.IdealSheafData.comap_sup]
    change restrictIdeal E[i] U ⊔ restrictIdeal Z U = _
    rw [hb i hi j he,hz]
    rw [EtaleChart.coordIdeal,EtaleChart.coordIdeal,EtaleChart.coordIdeal,
      MonomialChart.coordSubspaceIdeal_insert, Scheme.IdealSheafData.comap_sup]

theorem smooth_comap_open {S : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (Z : X.IdealSheafData) (p : X ⟶ S) [Smooth (Z.subschemeι ≫ₘ p)] :
    Smooth ((Z.comap f).subschemeι ≫ₘ f ≫ₘ p) := by
  let j := pullback.fst f Z.subschemeι
  have h : j.ker = (Z.comap f).subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Z.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι]
  have := IsClosedImmersion.isIso_lift _ _ h
  rw [← IsClosedImmersion.lift_fac j (Z.comap f).subschemeι h.le, Category.assoc,
    ← Category.assoc j, pullback.condition, Category.assoc]
  infer_instance

theorem smooth_restrict_center [Smooth q] {E : List X.IdealSheafData} {Z D : X.IdealSheafData}
    (h : HasSNCWith q Z E) (hD : D ∈ E) (b : Y ⟶ D.subscheme) [IsOpenImmersion b] :
    Smooth ((Z.comap (b ≫ₘ D.subschemeι)).subschemeι ≫ₘ (b ≫ₘ D.subschemeι) ≫ₘ q) := by
  have hs := smooth_meet h hD
  have he : (D ⊔ Z).subschemeι.ker = ((Z.comap D.subschemeι).subschemeι ≫ₘ D.subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι,ker_inter,D.ker_subschemeι]
  have := IsClosedImmersion.isIso_lift _ _ he
  have sm : Smooth ((Z.comap D.subschemeι).subschemeι ≫ₘ D.subschemeι ≫ₘ q) := by
    rw [← Category.assoc, ← IsClosedImmersion.lift_fac _ _ he.le, Category.assoc]
    infer_instance
  rw [Scheme.IdealSheafData.comap_comp,Category.assoc b]
  exact smooth_comap_open b _ _

theorem ker_le_range {T : Scheme.{0}} (f : Y ⟶ X) (g : T ⟶ X) [AlgebraicGeometry.IsReduced T]
    (h : Set.range g ⊆ Set.range f) : f.ker ≤ g.ker := by
  rw [← Scheme.Hom.ker_comp_of_isIso (𝟙 _) g, Scheme.Hom.ker_comp,
    Scheme.Hom.ker_eq_bot_of_isIso (𝟙 T), Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff,
    ← Scheme.IdealSheafData.support_eq_top_iff, Scheme.IdealSheafData.support_comap]
  exact top_unique fun z _ => f.range_subset_ker_support (h (Set.mem_range_self z))

variable {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {W : Source p}

theorem boundary_piece {E : List W.Y.IdealSheafData} {Z D : W.Y.IdealSheafData}
    (h : HasSNCWith (W.f ≫ₘ p) Z E) (hD : D ∈ E) (hd : IsSmoothDivisor (W.f ≫ₘ p) D)
    (x : W.Y) (hx : x ∈ D.support) :
    ∃ b : Prime W, x ∈ Set.range b.c.i ∧ Smooth ((Z.comap b.c.i).subschemeι ≫ₘ b.c.i ≫ₘ W.f ≫ₘ p) := by
  change x ∈ (D.support : Set _) at hx
  rw [← D.range_subschemeι] at hx
  obtain ⟨y,rfl⟩ := hx
  let C := irreducibleComponent y
  have hc : C ∈ irreducibleComponents D.subscheme := irreducibleComponent_mem_irreducibleComponents _
  obtain ⟨b,hb,_⟩ := IAS.one_piece (W := W) D hd C hc
  refine ⟨b,by rw [hb]; exact ⟨_,mem_irreducibleComponent,rfl⟩,?_⟩
  have hcl := isClopen_irreducibleComponent_of_smooth _ hd.2 hc
  let U : D.subscheme.Opens := ⟨C,hcl.isOpen⟩
  have hi : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _
    (by rw [U.range_ι]; exact hcl.isClosed)
  let j := U.ι ≫ₘ D.subschemeι
  have hr : Set.range b.c.i = Set.range j := by
    rw [hb, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, U.range_ι]
    rfl
  have := b.c.closed
  have hs := hd.2
  have := isReduced_of_smooth (D.subschemeι ≫ₘ W.f ≫ₘ p)
  have he : j.ker = b.c.i.ker := le_antisymm (ker_le_range _ _ hr.le) (ker_le_range _ _ hr.ge)
  let f := IsClosedImmersion.lift j b.c.i he.le
  have : IsIso f := IsClosedImmersion.isIso_lift _ _ he
  have hf : (f ≫ₘ U.ι) ≫ₘ D.subschemeι = b.c.i := by
    rw [Category.assoc]; exact IsClosedImmersion.lift_fac _ _ _
  rw [← hf]
  exact smooth_restrict_center h hD _

theorem equal_height_generic (A : Source p) (x : A.Y)
    (h : Order.height x = Order.height (genericPoint A.Y)) : x = genericPoint A.Y := by
  by_contra ne
  have lt : x < genericPoint A.Y := ⟨genericPoint_specializes _,fun v =>
    ne (Specializes.antisymm v (genericPoint_specializes _)).eq⟩
  exact (Order.height_strictMono lt (h.trans_lt (lt_top_iff_ne_top.mpr A.finiteDim))).ne h

variable {M A : Source p} {g : M.Y ⟶ W.Y} {Z : W.Y.IdealSheafData}

/-- Identify a prime with the strict transform by its generic point off the centre.
    Reducedness upgrades the equality of supports to the required kernel equality. -/
theorem strict_step (hb : IsBlowupAlongIdealSheaf g Z) (b : Prime W)
    (j : A.Y ⟶ M.Y) [IsClosedImmersion j] (x : A.Y)
    (hx : x = genericPoint A.Y) (he : g (j x) = b.c.i (genericPoint b.c.D.Y))
    (ho : g (j x) ∉ Z.support) :
    ∃ f : A.Y ⟶ b.c.D.Y, f ≫ₘ b.c.i = j ≫ₘ g ∧ IsBlowupAlongIdealSheaf f (Z.comap b.c.i) := by
  subst x
  have := source_noetherian p W
  have := source_noetherian p M
  have := b.c.closed
  have := isProper_of_isBlowupAlongIdealSheaf hb
  have hr : Set.range (j ≫ₘ g) = Set.range b.c.i := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      exact ((genericPoint_specializes y).map (j ≫ₘ g).continuous).mem_closed
        b.c.i.isClosedEmbedding.isClosed_range (show g (j (genericPoint A.Y)) ∈ Set.range b.c.i by
          rw [he]; exact Set.mem_range_self _)
    · rintro _ ⟨y,rfl⟩
      exact ((genericPoint_specializes y).map b.c.i.continuous).mem_closed
        (j ≫ₘ g).isClosedMap.isClosed_range ⟨_,he⟩
  have hk := ker_le_range _ _ hr.le
  let f := IsClosedImmersion.lift _ _ hk
  have eq : f ≫ₘ b.c.i = j ≫ₘ g := IsClosedImmersion.lift_fac ..
  refine ⟨f,eq,isBlowup_of_ker_eq_strictTransform _ _ _ hb _ ?_ f eq⟩
  let D := b.c.i.ker
  let T := strictTransform g Z D
  have hs : (D.support : Set W.Y) = Set.range b.c.i := by
    rw [Scheme.Hom.support_ker,b.c.i.isClosedEmbedding.isClosed_range.closure_eq]
  have hu : (T.support : Set M.Y) = Set.range j := by
    rw [support_strictTransform,hs]
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ j.isClosedEmbedding.isClosed_range
      rintro z ⟨hz,hz'⟩
      obtain ⟨y,hy⟩ := hr.ge hz
      let U : W.Y.Opens := Z.support.compl
      have h := hb.restrict U
      have htop : Z.comap U.ι = ⊤ := comap_eq_top_of_notMem_support _ _ (fun t => t.2)
      rw [htop] at h
      have := h.isIso_of_top
      exact ⟨y,(iso_preimage g U (g z) hz').unique hy rfl⟩
    · rintro _ ⟨y,rfl⟩
      refine ((genericPoint_specializes y).map j.continuous).mem_closed isClosed_closure
        (subset_closure ?_)
      exact ⟨⟨_,he.symm⟩,ho⟩
  have hD : b.c.i.ker = D.subschemeι.ker := D.ker_subschemeι.symm
  have := IsClosedImmersion.isIso_lift _ _ hD
  have := isReduced_of_isOpenImmersion (IsClosedImmersion.lift _ _ hD.le)
  have := isReduced_subscheme_strictTransform g Z D hb
  have ht : Set.range T.subschemeι = Set.range j := T.range_subschemeι.trans hu
  exact (le_antisymm (ker_le_range _ _ ht.le) (ker_le_range _ _ ht.ge)).trans T.ker_subschemeι

#print axioms smooth_meet
#print axioms boundary_piece
#print axioms strict_step
end H4.LM.Corrected.Pencil.Deformation
