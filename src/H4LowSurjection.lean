import H4LowPrimes

/-!
# CH²(V) → CH²(V over F(Y))

Two applications of localization, over V and then over the closures
of codimension-one points. Integral generation is sufficient for any
coefficient parameter, including 8.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag Product
variable {S V Y T D : Scheme.{0}} [IsIntegral V] [IsIntegral Y]
    (v : V ⟶ S) (s : Y ⟶ S)
open scoped Classical

omit [IsIntegral V] [IsIntegral Y] in
theorem iso_degree (e : V ≅ Y) (m : ℤ) (k : ℕ) {a : CH V m}
    (ha : a ∈ degree V m k) : closedPush e.hom m a ∈ degree Y m k := by
  obtain ⟨z,hz,rfl⟩ := ha
  refine ⟨closedCycle e.hom z, ?_, (closedPush_mk _ _ _).symm⟩
  intro x hx
  by_cases h : x ∈ Set.range e.hom
  · obtain ⟨x,rfl⟩ := h
    rw [closedCycle_apply] at hx
    rw [coheight_eq_of_isOpenImmersion]
    exact hz x hx
  · exact (hx (closedCycle_outside _ _ _ h)).elim

omit [IsIntegral V] in
theorem other_onto (m : ℤ) (k : ℕ) (a : degree (fiber s v) m k) :
    ∃ b : CH (total v s) m, b ∈ degree (total v s) m k ∧ other v s m b = a.val := by
  obtain ⟨c,rfl⟩ := resDegree_surjective s v m k a
  let e := pullbackSymmetry v s
  refine ⟨closedPush e.inv m c.val,iso_degree e.symm m k c.property,?_⟩
  change resCH s v m (closedPush e.hom m (closedPush e.inv m c.val)) = resCH _ _ _ _
  rw [←closedPush_comp]
  simp only [e.inv_hom_id,closedPush_id]
  rfl

omit [IsIntegral V] [IsIntegral Y] in
theorem project_prime (g : Graded T) (m : ℤ) (t : T) :
    projectCH (uniform_of_dimension_formula g) m 2 (prime m t) =
      if Order.coheight t = 2 then prime m t else 0 := by
  change cl m (part 2 (Finsupp.single t 1)) = _
  by_cases h : Order.coheight t = 2
  · rw [if_pos h,part_fix (single_hom (k:=2) (by simpa using h))]; rfl
  · rw [if_neg h]
    have he : part 2 (Finsupp.single t 1) = 0 := by
      ext u
      by_cases e : u = t
      · subst u
        simp [part_apply,h]
      · simp [part_apply,Finsupp.single_eq_of_ne e]
    rw [he,map_zero]

/-- The two generation statements are needed at different fields. -/
structure SectionsAt (m : ℤ) : Prop where
  square : GeneratedAt v s 2 m
  linear : ∀ {D : Scheme.{0}} [IsIntegral D] (i : D ⟶ V) [IsClosedImmersion i],
    Order.coheight (i (genericPoint D)) = 1 → Generated (i ≫ v) s 1

abbrev Sections := SectionsAt v s 0

variable [AlgebraicGeometry.IsNoetherian (total v s)]
  [∀ x, IrreducibleSpace ((pullback.fst v s).fiber x)]
  [Flat (pullback.fst v s)] [LocallyOfFinitePresentation (pullback.fst v s)]
  (a : FiberConditions (pullback.fst v s)) (g : Graded (total v s))

/-- Flat pullback followed by restriction to the generic point of Y. -/
def changeBase (m : ℤ) : CH V m →+ CH (fiber s v) m :=
  (other v s m).comp (pullCH (pullback.fst v s) a m)

include g in
omit [IsIntegral Y] in
theorem pull_degree (m : ℤ) {k : ℕ} {z : CH V m} (hz : z ∈ degree V m k) :
    pullCH (pullback.fst v s) a m z ∈ degree (total v s) m k := by
  obtain ⟨w,hw,rfl⟩ := hz
  refine ⟨H4.LM.BaseChange.pullCycle (pullback.fst v s) w,?_,rfl⟩
  intro t ht
  have he := H4.Generic.Cycles.Flag.support _ w t ht
  rw [coeff _ _ _ he] at ht
  exact (congrArg Order.coheight he).symm.trans (lift_dim _ a g (hw _ ht))

def resTwo (dim : Graded (total v s)) (m : ℤ) : degree V m 2 →+ degree (fiber s v) m 2 :=
  ((changeBase v s a m).domRestrict _).codRestrict _ (by
    intro z
    exact (resDegree s v m 2
      ⟨_,iso_degree (pullbackSymmetry v s) m 2 (pull_degree v s a dim m z.property)⟩).property)

omit [IsIntegral V] in
private theorem full {m : ℤ} {t : total v s}
    (ht : Order.coheight (pullback.fst v s t) = 2)
    (he : liftPoint (pullback.fst v s) (pullback.fst v s t) = t) :
    other v s m (prime m t) ∈ (degree V m 2).map (changeBase v s a m) := by
  refine ⟨prime m (pullback.fst v s t),⟨_,single_hom (k:=2) (by simpa using ht),rfl⟩,?_⟩
  change other v s m (cl m (H4.LM.BaseChange.pullCycle (pullback.fst v s)
    (Finsupp.single (pullback.fst v s t) 1))) = _
  rw [pull_eq]
  change other v s m (cl m (Finsupp.mapDomain _ _)) = _
  rw [Finsupp.mapDomain_single,he]
  rfl

include a g in
/-- A vertical prime over a divisor is reduced on the product of its
reduced closure with Y. -/
theorem vertical {r : ℤ} (gen : SectionsAt v s r) {m : ℤ} (P : AddSubgroup (CH (total v s) m))
    (off : ∀ t, Order.coheight t ≠ 2 → prime m t ∈ P)
    (fromBase : ∀ t, Order.coheight (pullback.fst v s t) = 2 →
      liftPoint (pullback.fst v s) (pullback.fst v s t) = t → prime m t ∈ P)
    (right : ∀ t, pullback.snd v s t ≠ genericPoint Y → prime m t ∈ P)
    (t : total v s) (hv : pullback.fst v s t ≠ genericPoint V) : prime m t ∈ P := by
  by_cases ht : Order.coheight t = 2
  swap
  · exact off t ht
  rcases prime_cases _ a g ht hv with ⟨he,hd⟩ | ⟨hd,hl⟩
  · exact fromBase _ hd he
  obtain ⟨D,i,hD,hi,hx⟩ := H4.LM.existsIntegralClosure (pullback.fst v s t)
  let j := overDivisor v s i
  have : AlgebraicGeometry.IsNoetherian (total (i ≫ v) s) :=
    by
      have := LocallyOfFiniteType.isLocallyNoetherian j
      have := QuasiCompact.compactSpace_of_compactSpace j
      exact ⟨⟩
  obtain ⟨z,hz⟩ := (over_range v s i t).mpr ⟨_,hx⟩
  have d1 := dim_over v s i ht hv hx hl hz
  let R := P.comap (closedPush j m)
  have step (y : total (i ≫ v) s) : prime m y ∈ R ↔ prime m (j y) ∈ P := by
    change closedPush j m (QuotientAddGroup.mk (Finsupp.single y 1)) ∈ P ↔ _
    rw [closedPush_single]; rfl
  rw [←hz]
  apply (step z).mp
  refine eliminate (i ≫ v) s (gen.linear i (by rwa [hx])) R ?_ ?_
    (single_hom (k:=1) (by simpa using d1))
  · intro y hy
    apply (step y).mpr
    by_cases he : Order.coheight (j y) = 2
    swap
    · exact off _ he
    let p := pullback.fst v s
    have lt : p (j y) < p t := by
      rw [show p (j y) = i (pullback.fst (i ≫ v) s y) from over_fst v s i y,←hx]
      exact (closed_lt_iff i).mpr (strict_generic hy)
    have vy : p (j y) ≠ genericPoint V := fun e =>
      lt.not_ge (e.symm ▸ genericPoint_specializes (p t))
    rcases prime_cases p a g he vy with ⟨h,h'⟩ | ⟨_,h⟩
    · exact fromBase _ h' h
    · exact (no_three he h (lift_lt p lt) (lift_lt p (strict_generic hv))).elim
  · intro y hy
    exact (step y).mpr (right _ (by rw [show pullback.snd v s (j y) =
      pullback.snd (i ≫ v) s y from over_snd v s i y]; exact hy))

/-- Surjectivity in codimension two, with no assumption of injectivity of
the map to a splitting field or of a torsion classification. -/
theorem surjectiveAt {m : ℤ} (gen : SectionsAt v s m) : Function.Surjective (resTwo v s a g m) := by
  intro y
  obtain ⟨b,hb,hby⟩ := other_onto v s m 2 y
  let P := ((degree V m 2).map (changeBase v s a m)).comap
    ((other v s m).comp (projectCH (uniform_of_dimension_formula g) m 2))
  have mem (t : total v s) : prime m t ∈ P ↔ (if Order.coheight t = 2 then
      other v s m (prime m t) else 0) ∈ (degree V m 2).map (changeBase v s a m) := by
    rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,project_prime g,apply_ite (other v s m),map_zero]
  have r (t : total v s) (ht : pullback.snd v s t ≠ genericPoint Y) : prime m t ∈ P := by
    rw [mem,other_vertical v s m t ht,ite_self]
    exact AddSubgroup.zero_mem _
  have hP : b ∈ P := by
    obtain ⟨w,hw,rfl⟩ := hb
    refine eliminateAt v s gen.square P (vertical v s a g gen P ?_ ?_ r) r hw
    · intro t ht
      rw [mem,if_neg ht]
      exact AddSubgroup.zero_mem _
    · intro t ht e
      rw [mem]
      split
      · exact full v s a ht e
      · exact AddSubgroup.zero_mem _
  rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,projectCH_fix _ hb,hby] at hP
  obtain ⟨x,hx,hxy⟩ := AddSubgroup.mem_map.mp hP
  exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩

theorem surjective (gen : Sections v s) (m : ℤ) : Function.Surjective (resTwo v s a g m) :=
  surjectiveAt v s a g ⟨Generated.at_coeff v s gen.square m,gen.linear⟩

#print axioms surjectiveAt
#print axioms surjective
end H4.Generic.Cycles.Low
end
