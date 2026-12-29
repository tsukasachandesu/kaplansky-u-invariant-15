import H4DeformTotal

/-! # Summing the exceptional primes of a marked sequence

Accumulate the exceptional factors **forwards**. No controlled transform is
identified with a strict transform, and a Cartier centre is not discarded.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka Desingularization.Blowup
open H4.LM H4.LM.LogModel H4.Generic.Cycles H4.Stacks433 H4.Stacks433.A3
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    [IsIntegral P] {d : ℤ} {A : Type*} [AddCommGroup A] [Module (ZMod 8) A]
    {C : Corrected p A} (F : C.Specialization d)
    (vanish : ∀ w ∈ {x : Decorated p | B.ParityPencil.Projective x}, val F w = 0)

private theorem tensor_val (W : Source p) (a b : Line W.Y) :
    val F ⟨W,[a.tensor b]⟩ = val F ⟨W,[a]⟩ + val F ⟨W,[b]⟩ := by
  exact (congrArg F.apply ((system p).gen_additive.law (Y := W) a b [])).trans (map_add _ _ _)

include vanish in
private theorem accumulate (W : Source p) (a : Line W.Y) {u : ∀ z : W.Y, LocalRing z}
    (hu : a.IsSection u) (es : List (Prime W)) :
    ∃ (b : Line W.Y) (v : ∀ z : W.Y, LocalRing z), b.IsSection v ∧
      (∀ z, Ideal.span {v z} = Ideal.span {u z} * (es.map fun e => Ideal.span {e.sectionValue z}).prod) ∧
      val F ⟨W,[b]⟩ = val F ⟨W,[a]⟩ + (es.map fun e => val F ⟨e.c.D,[]⟩).sum := by
  induction es generalizing a u with
  | nil => exact ⟨a,u,hu,by simp,by simp⟩
  | cons e es ih =>
    obtain ⟨b,v,hv,he,hs⟩ := ih _ (section_tensor hu e.isSection)
    refine ⟨b,v,hv,?_,?_⟩
    · intro z
      rw [he,List.map_cons,List.prod_cons,← mul_assoc,Ideal.span_singleton_mul_span_singleton]
    · have eq : val F ⟨W,[e.line]⟩ = val F ⟨e.c.D,[]⟩ :=
        invariant F vanish (.rel _ _ (.sectionCut [] e.cut))
      rw [hs,tensor_val,eq,List.map_cons,List.sum_cons,add_assoc]

variable [CharZero k] (V : Source p) {I : V.Y.IdealSheafData} {E : List V.Y.IdealSheafData}
    (s : MarkedSeq (V.f ≫ₘ p) I E) (hn : NonzeroOnComponents I)

abbrev StepPrime (i : Fin s.length) := Prime (level V s hn (i.val+1) i.isLt)

/-- Keep each prime on the level where it arises. The product condition records
scheme-theoretic multiplicities, not just the union of the supports. -/
structure PrimeLists where
  primes : ∀ i : Fin s.length, List (StepPrime V s hn i)
  component : ∀ i, ∀ e ∈ primes i, ∃ T ∈ irreducibleComponents (s.exceptional i.val).subscheme,
    Set.range e.c.i = (s.exceptional i.val).subschemeι '' T
  product : ∀ i : Fin s.length, ∀ z : s.obj (i.val+1), stalkIdeal (s.exceptional i.val) z =
    ((primes i).map fun e => Ideal.span {e.sectionValue z}).prod

omit [IsIntegral P] in
theorem prime_lists : Nonempty (PrimeLists V s hn) := by
  have smoothE (i : Fin s.length) :
      IsSmoothDivisor ((level V s hn (i.val+1) i.isLt).f ≫ₘ p) (s.exceptional i.val) := by
    have sm : Smooth (s.structMap i.val ≫ₘ V.f ≫ₘ p) := s.smooth_structMapOver _ i.isLt.le
    have := s.center_smooth i.val i.isLt
    change IsSmoothDivisor ((s.structMap (i.val+1) ≫ₘ V.f) ≫ₘ p) _
    rw [BlowupSeq.structMap_succ, Category.assoc, Category.assoc]
    exact isSmoothDivisor_exceptionalIdeal_nil (hasSNCWith_nil_of_smooth _ _)
      (s.isBlowup_blowupMap _ i.isLt)
  choose es he hp using fun i : Fin s.length =>
    component_product (M := level V s hn (i.val+1) i.isLt) _ (smoothE i)
  exact ⟨⟨es,he,hp⟩⟩

variable (L : PrimeLists V s hn)

def contribution (i : Fin s.length) :=
  ((L.primes i).map fun e => val F ⟨e.c.D,[]⟩).sum

/- The cumulative line accounts for the difference between the total transform
and the marked ideal. We never need to divide a section by another section. -/
include vanish in
private theorem prefix_line (n : ℕ) (h : n ≤ s.length) :
    ∃ (a : Line (s.obj n)) (u : ∀ z : s.obj n, LocalRing z), a.IsSection u ∧
      (∀ z, stalkIdeal (I.comap (s.structMap n)) z = Ideal.span {u z} * stalkIdeal (s.ideal n) z) ∧
      val F ⟨level V s hn n h,[a]⟩ = ∑ i : Fin n, contribution F V s hn L (i.castLE h) := by
  induction n with
  | zero =>
    refine ⟨Line.trivial _,fun _ => 1,?_,?_,?_⟩
    · intro x
      simp only [Line.trivial, Pi.one_apply, inv_one, Units.val_one, mul_one]
      exact GermAt.one x
    · intro z
      rw [s.ideal_zero,Ideal.span_singleton_one,← Ideal.one_eq_top,one_mul]
    · have eq := (system p).gen_additive.sect (Y := level V s hn 0 h) (l := Line.trivial _)
        (ds := []) [] (cut_empty _ _ (fun _ => rfl))
      simp only [List.map_nil, List.sum_nil] at eq
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact (congrArg F.apply eq).trans (map_zero _)
  | succ n ih =>
    have h0 := Nat.le_of_succ_le h
    obtain ⟨a,u,hu,he,hv⟩ := ih h0
    let W := level V s hn n h0
    let Y := level V s hn (n+1) h
    let g : Y.Y ⟶ W.Y := s.blowupMap n
    let i : Fin s.length := ⟨n,h⟩
    have hg : g ≫ₘ W.f = Y.f := by
      change s.blowupMap n ≫ₘ s.structMap n ≫ₘ V.f = s.structMap (n+1) ≫ₘ V.f
      rw [BlowupSeq.structMap_succ, Category.assoc]
    have sm : Smooth (s.structMap n ≫ₘ V.f ≫ₘ p) := s.smooth_structMapOver n h0
    have := s.center_smooth n h
    have step := snc_chain (U := Y) (V := W) g hg (s.isBlowup_blowupMap n h)
      (snc_of_smooth (s.structMap n ≫ₘ V.f ≫ₘ p) (s.center n)) [a]
    obtain ⟨b,v,hb,hprod,hs⟩ := accumulate F vanish Y _ (section_pull g hu) (L.primes i)
    refine ⟨b,v,hb,?_,?_⟩
    · intro z
      rw [BlowupSeq.structMap_succ, Scheme.IdealSheafData.comap_comp, stalkIdeal_comap,
        he,Ideal.map_mul,Ideal.map_span,Set.image_singleton,← stalkIdeal_comap,
        ← s.ideal_succ n h,stalkIdeal_mul,← mul_assoc,hprod]
      rw [← L.product i]
      rfl
    · have hval : val F ⟨Y,[Line.pull g a]⟩ = val F ⟨W,[a]⟩ := invariant F vanish step
      rw [hs,hval,hv,Fin.sum_univ_castSucc (n := n)]
      rfl

include vanish in
theorem divisor_sum (done : s.finalIdeal = ⊤) (a : Line V.Y) {u : ∀ z : V.Y, LocalRing z}
    (hu : a.IsSection u) (he : ∀ z, stalkIdeal I z = Ideal.span {u z}) :
    val F ⟨V,[a]⟩ = ∑ i : Fin s.length, contribution F V s hn L i := by
  obtain ⟨b,v,hb,hprod,hs⟩ := prefix_line F vanish V s hn L s.length le_rfl
  let Y := level V s hn s.length le_rfl
  let g : Y.Y ⟶ V.Y := s.topMap
  have off : genericPoint V.Y ∉ I.support := by
    intro hη
    apply hn Set.univ (by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
    exact fun z _ => (genericPoint_specializes z).mem_closed I.support.isClosed hη
  let U : V.Y.Opens := I.support.compl
  have hi : IsIso (g ∣_ U) := iso_off V s
  let x : g ⁻¹ᵁ U := inv (g ∣_ U) (⟨genericPoint V.Y,off⟩ : U)
  have hz : g (genericPoint Y.Y) ∈ U :=
    (genericPoint_specializes x.val).mem_open (g ⁻¹ᵁ U).isOpen x.2
  have hunit : IsUnit (u (g (genericPoint Y.Y))) := by
    rw [← Ideal.span_singleton_eq_top,← he,← not_ne_iff,← mem_support_iff_stalkIdeal_ne_top]
    exact hz
  have e : (Line.pull g a).Equiv b := by
    apply equiv_of_span (section_pull g hu) hb (hunit.map (g.stalkMap (genericPoint Y.Y)).hom)
    intro z
    have h := hprod z
    change s.ideal s.length = ⊤ at done
    rw [done,stalkIdeal_top,← Ideal.one_eq_top,mul_one,stalkIdeal_comap,he,Ideal.map_span,
      Set.image_singleton] at h
    exact h
  have eq : Chain {x | B.ParityPencil.Projective x} ⟨V,[a]⟩ ⟨Y,[b]⟩ :=
    .trans _ _ _ (.symm _ _ (level_chain V s hn _ le_rfl [a]))
      (.rel _ _ (.iso (same_head Y _ _ [] e)))
  exact (invariant F vanish eq).trans hs

omit [IsIntegral P] [CharZero k] in
theorem level_dim (n : ℕ) (h : n ≤ s.length) : (level V s hn n h).dim = V.dim := by
  induction n with
  | zero =>
    have : IsIso (s.structMap 0) := by rw [BlowupSeq.structMap_zero]; infer_instance
    let g : (level V s hn 0 h).Y ⟶ V.Y := s.structMap 0
    unfold Source.dim
    rw [genericHeightOpen (V.f ≫ₘ p) g]
  | succ n ih =>
    have h0 := Nat.le_of_succ_le h
    let W := level V s hn n h0
    let Y := level V s hn (n+1) h
    let g : Y.Y ⟶ W.Y := s.blowupMap n
    have hb : IsBlowupAlongIdealSheaf g (s.center n) := s.isBlowup_blowupMap n h
    have := LocallyOfFiniteType.isLocallyNoetherian (W.f ≫ₘ p)
    obtain ⟨x,hx⟩ := Relative.off_center (U := Y) (V := W) hb
    have small : ((s.center n).support : Set (s.obj n)) ≠ Set.univ := fun e =>
      hx (.inr (e.symm ▸ Set.mem_univ x))
    obtain ⟨_,T,_,hd,hi⟩ := isIntegral_and_exists_dense_isIso_restrict _ _ g _ hb small
    have : Nonempty (g ⁻¹ᵁ T).toScheme := hd.nonempty.to_subtype
    have := isIntegral_of_isOpenImmersion (g ⁻¹ᵁ T).ι
    refine Eq.trans (b := W.dim) ?_ (ih h0)
    unfold Source.dim
    rw [genericHeightOpen (Y.f ≫ₘ p) (g ⁻¹ᵁ T).ι,
      genericHeightOpen (W.f ≫ₘ p) ((g ∣_ T) ≫ₘ T.ι)]

open H4.Work.T06 H4.LM.Truncated
variable [Smooth p] [QuasiCompact p] [CompactSpace P]

/-- The input divisor need not be smooth. The same correction works for all
three components, and the principalization and its prime lists are constructed. -/
theorem divisor_difference (a : Line V.Y) {u : ∀ z : V.Y, LocalRing z}
    (hu : a.IsSection u) (he : ∀ z, stalkIdeal I z = Ideal.span {u z}) :
    let s := kollarPrincipalization k V.Y (V.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
    let C := corrected (B.canonical p)
    let d := Corrected.codim V + 1
    ∃ (L : PrimeLists V s hn) (γ : C.M (d+3)),
      integral A6.charts d ⟨V,[a]⟩ -
        (∑ i : Fin s.length, ((L.primes i).map fun e => C.gen e.c.D).sum) = C.v γ.val := by
  intro s C d
  obtain ⟨L⟩ := prime_lists V s hn
  have done : s.finalIdeal = ⊤ := isPrincAlg_kollarPrincipalization.final_eq_top
    k V.Y (V.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
  let H := A6.intersection (p := p) d
  let F := H.specialization
  have vanish : ∀ w ∈ {x : Decorated p | B.ParityPencil.Projective x}, val F w = 0 := by
    intro w hw
    change (system p).lift (Intersection.value _ d) H.additive ((system p).gen w) = 0
    exact ((system p).lift_gen _ H.additive w).trans
      ((QuotientAddGroup.eq_zero_iff _).mpr (B.ParityPencil.Projective.multiples hw d))
  have eq := divisor_sum F vanish V s hn L done a hu he
  have hmem : integral A6.charts d ⟨V,[a]⟩ -
      (∑ i : Fin s.length, ((L.primes i).map fun e => C.gen e.c.D).sum) ∈ C.multiples d := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [QuotientAddGroup.mk_sub,sub_eq_zero,QuotientAddGroup.mk_sum]
    have ha : val F ⟨V,[a]⟩ = (QuotientAddGroup.mk' (C.multiples d)) (integral A6.charts d ⟨V,[a]⟩) :=
      (system p).lift_gen _ H.additive _
    refine ha.symm.trans (eq.trans ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (QuotientAddGroup.mk' (C.multiples d)) _
    rw [map_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    have hc : Corrected.codim e.c.D = d := by
      have hdim := e.c.codim
      rw [level_dim] at hdim
      unfold d Corrected.codim
      omega
    change F.apply ((system p).gen ((system p).bare e.c.D)) = _
    rw [F.bare, if_pos hc]
    rfl
  obtain ⟨γ,hγ,hg⟩ := hmem
  exact ⟨L,⟨γ,hγ⟩,hg.symm⟩

#check @divisor_difference
#print axioms prime_lists
#print axioms divisor_sum
#print axioms level_dim
#print axioms divisor_difference
end H4.LM.Corrected.Pencil.Deformation
end
