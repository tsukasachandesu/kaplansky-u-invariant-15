import H4DeformPair

/-! # Removing all components of the exceptional divisor in the pencil

`Move.exceptional` can be used once per prime. The centre need not be connected,
and the strict transform need not be disjoint from the exceptional locus.
-/
open AlgebraicGeometry CategoryTheory Hironaka TopologicalSpace
open H4.LM H4.LM.LogModel H4.Generic.Cycles Desingularization.Blowup
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {M U V : Source p}

/-- Each stalk sees either exactly one component of `E`, with its full
scheme-theoretic ideal, or only unit factors. -/
theorem component_product (E : M.Y.IdealSheafData) (hE : IsSmoothDivisor (M.f ≫ p) E) :
    ∃ es : List (Prime M),
      (∀ e ∈ es, ∃ C ∈ irreducibleComponents E.subscheme, Set.range e.c.i = E.subschemeι '' C) ∧
      ∀ z : M.Y, stalkIdeal E z = (es.map fun e => Ideal.span {e.sectionValue z}).prod := by
  classical
  have := source_noetherian p M
  have := isNoetherian_of_locallyOfFiniteType E.subschemeι
  let F := irreducibleComponents E.subscheme
  let := (NoetherianSpace.finite_irreducibleComponents (α := ↥E.subscheme)).fintype
  choose f hf he using fun c : F => IAS.one_piece (W := M) E hE c.val c.property
  refine ⟨Finset.univ.toList.map f, ?_, ?_⟩
  · intro e h
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact ⟨c.val,c.property,hf c⟩
  intro z
  rw [List.map_map, Finset.prod_map_toList]
  have away (c : F) (h : z ∉ E.subschemeι '' c.val) : Ideal.span {(f c).sectionValue z} = 1 := by
    rw [← hf] at h
    rw [Ideal.one_eq_top]
    exact Ideal.span_singleton_eq_top.mpr ((f c).outside _ z ((f c).mem _) h)
  by_cases hz : z ∈ Set.range E.subschemeι
  · obtain ⟨x,rfl⟩ := hz
    let c : F := ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    rw [Fintype.prod_eq_single c]
    · have h : E.subschemeι x ∈ Set.range (f c).c.i := by
        rw [hf]; exact ⟨x,mem_irreducibleComponent,rfl⟩
      obtain ⟨t, ht⟩ := h
      simp only [Function.comp_apply]
      rw [← ht]
      exact (he c t).symm.trans ((f c).inside _ _ ((f c).mem _))
    · intro d hd
      apply away
      rintro ⟨y, hy, hyx⟩
      obtain rfl := E.subschemeι.injective hyx
      have hcl := isClopen_irreducibleComponent_of_smooth _ hE.2 d.property
      have hle : c.val ⊆ d.val := irreducibleComponent_subset_connectedComponent.trans
        (hcl.connectedComponent_subset hy)
      exact hd (Subtype.ext (le_antisymm (c.property.2 d.property.1 hle) hle))
  · have ht : stalkIdeal E z = ⊤ := by
      apply not_ne_iff.mp
      rw [← mem_support_iff_stalkIdeal_ne_top]
      rw [E.range_subschemeι] at hz
      exact hz
    rw [ht, ← Ideal.one_eq_top]
    exact (Finset.prod_eq_one (fun d _ => away d (fun h => hz (Set.image_subset_range _ _ h)))).symm

variable {B : Set (Decorated p)}

private theorem remove_list (t : List (Line M.Y)) (c : Line M.Y) {u : ∀ z : M.Y, LocalRing z}
    (hu : c.IsSection u) (es : List (Prime M))
    (hb : ∀ e ∈ es, (⟨e.c.D,t.map (Line.pull e.c.i)⟩ : Decorated p) ∈ B)
    (a : Line M.Y) {s : ∀ z : M.Y, LocalRing z} (hs : a.IsSection s)
    (hn : IsUnit (s (genericPoint M.Y)))
    (h : ∀ z : M.Y, Ideal.span {u z} = Ideal.span {s z} *
      (es.map fun e => Ideal.span {e.sectionValue z}).prod) :
    Chain B ⟨M,c :: t⟩ ⟨M,a :: t⟩ := by
  induction es generalizing a s with
  | nil =>
    have he := equiv_of_span hs hu hn (fun z => by simpa using (h z).symm)
    exact .rel _ _ (.iso (same_head M c a t he.symm))
  | cons e es ih =>
    refine .trans _ _ _ (ih (fun d hd => hb d (List.mem_cons_of_mem _ hd)) _
      (section_tensor hs e.isSection) (hn.mul e.nonzero) ?_) ?_
    · intro z
      rw [h, List.map_cons, List.prod_cons, ← mul_assoc,
        Ideal.span_singleton_mul_span_singleton]
    · exact .rel _ _ (.exceptional a t e.cut (by simpa using hb e List.mem_cons_self))

variable [CharZero k] {D J : V.Y.IdealSheafData} {π : M.Y ⟶ total V}

/-- A deformation comparison for an arbitrary SNC centre, conditional only on
membership of the individual exceptional pieces with their pulled-back lines. -/
theorem blowup_chain (g : U.Y ⟶ V.Y) (hg : (g ≫ V.f) = U.f)
    (hb : WeakFactorisation.IsBlowup g J) (hc : WeakFactorisation.IsSNCCentre D J)
    (hπ : IsBlowupAlongIdealSheaf π (centreIdeal V J)) (hover : (π ≫ (ambient V).f) = M.f)
    (ls : List (Line V.Y))
    (proj : ∀ e : Prime M, ∀ C ∈ irreducibleComponents (exceptionalIdeal π (centreIdeal V J)).subscheme,
      Set.range e.c.i = (exceptionalIdeal π (centreIdeal V J)).subschemeι '' C →
      (⟨e.c.D,ls.map (Line.pull (e.c.i ≫ π ≫ down V))⟩ : Decorated p) ∈ B) :
    Chain B ⟨U,ls.map (Line.pull g)⟩ ⟨V,ls⟩ := by
  let t := ls.map (Line.pull (π ≫ down V))
  obtain ⟨a,b,ha,hb',hA,hB,_⟩ := strict_pair (U := U) (V := V) (M := M) g hg hb hc hπ hover ls
  have hs := centre_smooth V J (smooth_of_snc (V.f ≫ p) hc)
  have hE := isSmoothDivisor_exceptionalIdeal_nil
    (hasSNCWith_nil_of_smooth ((ambient V).f ≫ p) (centreIdeal V J)) hπ
  rw [← Category.assoc, hover] at hE
  obtain ⟨es, hmem, he⟩ := component_product (M := M) _ hE
  have hproj : ∀ e ∈ es, (⟨e.c.D,t.map (Line.pull e.c.i)⟩ : Decorated p) ∈ B := by
    intro e h
    obtain ⟨C,hC,hr⟩ := hmem e h
    have eq : t.map (Line.pull e.c.i) = ls.map (Line.pull (e.c.i ≫ π ≫ down V)) := by
      unfold t
      rw [List.map_map]
      exact List.map_congr_left fun l _ => (Line.pull_comp _ _ l).symm
    rw [eq]
    exact proj e C hC hr
  have comp := (pull_prime (W := ambient V) (M := M) π (infinityPrime V) a hA).trans
    (fibre_lines_pull_equiv V π).symm
  have step : Chain B ⟨M,a.line :: t⟩ ⟨M,b.line :: t⟩ := by
    refine .trans _ _ _ (.rel _ _ (.iso (same_head M _ _ t comp))) ?_
    refine remove_list (M := M) t _ (section_pull π (zeroPrime V).isSection) es hproj _
      b.isSection b.nonzero ?_
    intro z
    refine (pull_stalk (M := M) (W := ambient V) π (zeroPrime V) z).trans ?_
    change stalkIdeal ((zeroSection V).ker.comap π) z = _
    rw [hB, stalkIdeal_mul, prime_stalk, he]
  exact .trans _ _ _ (.rel _ _ (.iso hb')) (.symm _ _ (.trans _ _ _ (.rel _ _ (.iso ha))
    (.trans _ _ _ (.symm _ _ (.rel _ _ (.sectionCut t a.cut)))
      (.trans _ _ _ step (.rel _ _ (.sectionCut t b.cut))))))

#check @blowup_chain
#print axioms component_product
#print axioms blowup_chain
end H4.LM.Corrected.Pencil.Deformation
