import H4DeformDivisor

/-! # Retain only the prime divisors mapping isomorphically to centre components -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open H4.Generic.Cycles Desingularization.Blowup H4.LM H4.LM.LogModel H4.LM.Truncated H4.Stacks433 H4.Work.T06
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {Y W : Source p} {g : Y.Y ⟶ W.Y} {J : W.Y.IdealSheafData}

/-- The exceptional component itself maps onto an open and closed part of the centre. -/
def OverDivisor (g : Y.Y ⟶ W.Y) (J : W.Y.IdealSheafData) (e : Prime Y) : Prop :=
  ∃ r : e.c.D.Y ⟶ J.subscheme, IsOpenImmersion r ∧ IsClosedImmersion r ∧
    r ≫ₘ J.subschemeι = e.c.i ≫ₘ g

theorem exceptional_cases (hg : g ≫ₘ W.f = Y.f) (hb : IsBlowupAlongIdealSheaf g J)
    [Smooth (J.subschemeι ≫ₘ W.f ≫ₘ p)] (e : Prime Y)
    {T : Set (exceptionalIdeal g J).subscheme}
    (ht : T ∈ irreducibleComponents (exceptionalIdeal g J).subscheme)
    (he : Set.range e.c.i = (exceptionalIdeal g J).subschemeι '' T) :
    OverDivisor (W := W) g J e ∨ B.ParityPencil.Projective ⟨e.c.D,[]⟩ := by
  have hs : Smooth (J.subschemeι ≫ₘ W.f ≫ₘ p) := inferInstance
  have hk : J.subschemeι.ker ≤ (e.c.i ≫ₘ g).ker := by
    rw [J.ker_subschemeι, ← Scheme.Hom.ker_comp_of_isIso (𝟙 _) (e.c.i ≫ₘ g),
      Scheme.Hom.ker_comp, Scheme.Hom.ker_eq_bot_of_isIso,
      Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff,
      ← Scheme.IdealSheafData.support_eq_top_iff, Scheme.IdealSheafData.support_comap]
    refine top_unique fun x _ => ?_
    apply (Scheme.IdealSheafData.mem_support_comap (f := g) (I := J) (x := e.c.i x)).mp
    change e.c.i x ∈ ((exceptionalIdeal g J).support : Set Y.Y)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.image_subset_range _ _ (he ▸ Set.mem_range_self x)
  let f := IsClosedImmersion.lift _ _ hk
  let C := irreducibleComponent (f (genericPoint e.c.D.Y))
  have hC : C ∈ irreducibleComponents J.subscheme := irreducibleComponent_mem_irreducibleComponents _
  have hcl := isClopen_irreducibleComponent_of_smooth _ hs hC
  let U : J.subscheme.Opens := ⟨C,hcl.isOpen⟩
  have hi : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _
    (by rw [U.range_ι]; exact hcl.isClosed)
  have hr : Set.range f ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x,rfl⟩
    exact ((genericPoint_specializes x).map f.continuous).mem_closed hcl.isClosed
      mem_irreducibleComponent
  let r := IsOpenImmersion.lift U.ι f hr
  let j := U.ι ≫ₘ J.subschemeι
  have w : e.c.i ≫ₘ g = r ≫ₘ j := by
    unfold j r
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact (IsClosedImmersion.lift_fac ..).symm
  have sm : Smooth (j ≫ₘ W.f ≫ₘ p) := by unfold j; rw [Category.assoc]; infer_instance
  have : IrreducibleSpace U.toScheme := Subtype.irreducibleSpace hC.1
  have := isReduced_of_smooth (j ≫ₘ W.f ≫ₘ p)
  have := isIntegral_of_irreducibleSpace_of_isReduced U.toScheme
  let Z : Source p := {
    Y := U.toScheme
    f := j ≫ₘ W.f
    smooth := by rw [Category.assoc]; exact sm
    compact := by rw [Category.assoc]; infer_instance
    qp := by
      obtain ⟨n,l,hl,h⟩ := W.qp
      exact ⟨n,j ≫ₘ l,inferInstance,by simp only [Category.assoc,h]⟩ }
  have hj : J ≤ j.ker := by
    simpa using U.ι.le_ker_comp J.subschemeι
  obtain ⟨x,hx⟩ := Relative.off_center (U := Y) (V := W) hb
  have nz : NonzeroOnComponents J := by
    rw [nonzeroOnComponents_iff, irreducibleComponents_eq_singleton]
    rintro _ (rfl : _ = Set.univ) h
    exact hx (.inr (h (Set.mem_univ x)))
  have : IsIntegral (pullback g j) := DeformationAtlas.integral_preimage (p := W.f ≫ₘ p)
    (DeformationAtlas.ofSquare hb hj (IsPullback.of_hasPullback g j)) nz
  have sq := prime_square (Z := Z) ht he j hj r w
  let D := DeformationAtlas.ofSquare hb hj sq
  have charts : Fiber.Charts (Z.f ≫ₘ p) r (frames D.line) (e.c.D.dim - Z.dim) := by
    change Fiber.Charts ((j ≫ₘ W.f) ≫ₘ p) _ _ _
    rw [Category.assoc]
    exact DeformationAtlas.charts (p := W.f ≫ₘ p) D nz
  by_cases lt : Z.dim < e.c.D.dim
  · right
    have hover : r ≫ₘ Z.f = e.c.D.f := by
      change r ≫ₘ j ≫ₘ W.f = _
      rw [← Category.assoc,← w, Category.assoc,hg,e.c.overBase]
    exact bundle_over (Z := Z) (Y := e.c.D) r hover lt _ charts []
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt lt)] at charts
    have : IsIso r := charts.point
    exact .inl ⟨r ≫ₘ U.ι, inferInstance, inferInstance, (Category.assoc _ _ _).trans w.symm⟩

variable (V : Source p) {I : V.Y.IdealSheafData} {E : List V.Y.IdealSheafData}
    (s : MarkedSeq (V.f ≫ₘ p) I E) (hn : NonzeroOnComponents I) (L : PrimeLists V s hn)

def Survives (i : Fin s.length) (e : StepPrime V s hn i) : Prop :=
  OverDivisor (W := level V s hn i.val i.isLt.le) (s.blowupMap i.val) (s.center i.val) e

open Classical in
def residual (i : Fin s.length) := (L.primes i).filter fun e => decide (Survives V s hn i e)

theorem removed_projective (i : Fin s.length) (e : StepPrime V s hn i) (he : e ∈ L.primes i)
    (h : ¬ Survives V s hn i e) : B.ParityPencil.Projective ⟨e.c.D,[]⟩ := by
  let W := level V s hn i.val i.isLt.le
  let Y := level V s hn (i.val+1) i.isLt
  have hg : s.blowupMap i.val ≫ₘ W.f = Y.f := by
    change s.blowupMap i.val ≫ₘ s.structMap i.val ≫ₘ V.f = s.structMap (i.val+1) ≫ₘ V.f
    rw [BlowupSeq.structMap_succ,Category.assoc]
  have sm : Smooth ((s.center i.val).subschemeι ≫ₘ W.f ≫ₘ p) := by
    change Smooth ((s.center i.val).subschemeι ≫ₘ (s.structMap i.val ≫ₘ V.f) ≫ₘ p)
    rw [Category.assoc (s.structMap i.val)]
    exact s.center_smooth i.val i.isLt
  obtain ⟨T,ht,hr⟩ := L.component i e he
  exact (exceptional_cases (Y := Y) (W := W) hg (s.isBlowup_blowupMap i.val i.isLt) e ht hr).resolve_left h

variable [IsIntegral P] [Smooth p]

theorem remove_positive (i : Fin s.length) :
    let C := corrected (B.canonical p)
    ((L.primes i).map fun e => C.gen e.c.D).sum -
      ((residual V s hn L i).map fun e => C.gen e.c.D).sum ∈ C.multiples (Corrected.codim V + 1) := by
  classical
  intro C
  let N := C.multiples (Corrected.codim V + 1)
  have drop (e : StepPrime V s hn i) (he : e ∈ L.primes i) (h : ¬ Survives V s hn i e) :
      C.gen e.c.D ∈ N := by
    apply B.ParityPencil.Projective.generator (removed_projective V s hn L i e he h)
    have hd := e.c.codim
    rw [level_dim] at hd
    unfold Corrected.codim
    omega
  unfold residual
  generalize L.primes i = es at drop ⊢
  induction es with
  | nil => simp
  | cons e es ih =>
    have rest := ih fun t ht => drop t (List.mem_cons_of_mem _ ht)
    by_cases h : Survives V s hn i e
    · rw [List.filter_cons_of_pos (by simpa using h),List.map_cons,List.map_cons,
        List.sum_cons,List.sum_cons,add_sub_add_left_eq_sub]
      exact rest
    · rw [List.filter_cons_of_neg (by simpa using h),List.map_cons,List.sum_cons,add_sub_assoc]
      exact N.add_mem (drop e List.mem_cons_self h) rest

variable [QuasiCompact p] [CompactSpace P]

/-- All positive-dimensional projective fibres have been removed. Each remaining
summand is a smooth divisor in the ambient scheme just before its step. -/
theorem residual_difference (a : Line V.Y) {u : ∀ z : V.Y, LocalRing z}
    (hu : a.IsSection u) (he : ∀ z, stalkIdeal I z = Ideal.span {u z}) :
    let s := kollarPrincipalization k V.Y (V.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
    let C := corrected (B.canonical p)
    let d := Corrected.codim V + 1
    ∃ (L : PrimeLists V s hn) (γ : C.M (d+3)),
      integral A6.charts d ⟨V,[a]⟩ -
        (∑ i : Fin s.length, ((residual V s hn L i).map fun e => C.gen e.c.D).sum) = C.v γ.val := by
  intro s C d
  obtain ⟨L,γ,hγ⟩ := divisor_difference V hn a hu he
  have h₁ : integral A6.charts d ⟨V,[a]⟩ -
      (∑ i : Fin s.length, ((L.primes i).map fun e => C.gen e.c.D).sum) ∈ C.multiples d :=
    ⟨γ.val,γ.property,hγ.symm⟩
  have h₂ := (C.multiples d).sum_mem (t := Finset.univ) fun i _ => remove_positive V s hn L i
  rw [Finset.sum_sub_distrib] at h₂
  have h := (C.multiples d).add_mem h₁ h₂
  rw [sub_add_sub_cancel] at h
  obtain ⟨δ,hδ,e⟩ := h
  exact ⟨L,⟨δ,hδ⟩,e.symm⟩

#check @residual_difference
#print axioms exceptional_cases
#print axioms removed_projective
#print axioms remove_positive
#print axioms residual_difference
end H4.LM.Corrected.Pencil.Deformation
end
