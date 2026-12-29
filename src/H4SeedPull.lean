import H4SeedFrames

/-!
# アフィン空間を各ファイバーにもつ射の Chow 群への引き戻し

像の閉包について Noether 帰納法を用いる。余次元については上限を設けない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
namespace H4.Generic.Cycles.Frame
open Product Low H4.Generic.Cycles.Flag
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {E X : Scheme.{0}}

theorem finite_height (X : Scheme.{0}) [IsLocallyNoetherian X] (x : X) :
    Order.coheight x ≠ ⊤ := by
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset (U:=⊤) (x:=x) trivial
  obtain ⟨q,rfl⟩ := (show x ∈ Set.range hU.fromSpec by rwa [hU.range_fromSpec])
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  rw [coheight_eq_of_isOpenImmersion,← idealHeight_eq_coheight]
  exact Ideal.height_ne_top_of_isPrime

/-- 全ての体値点でのファイバーの記述。 -/
def AffineFibers (p : E ⟶ X) : Prop :=
  ∀ (K : Type) [Field K] (a : Spec (.of K) ⟶ X),
    ∃ n : ℕ, Nonempty (pullback a p ≅ Spec (.of (MvPolynomial (Fin n) K)))

variable (p : E ⟶ X) [∀ x, IrreducibleSpace (p.fiber x)]
  [Flat p] [LocallyOfFinitePresentation p]

private theorem fiber_zero (aff : AffineFibers p)
    {D : Scheme.{0}} [IsIntegral D] (i : D ⟶ X) [IsClosedImmersion i]
    (y : fiber i p) (e : liftPoint p (i (genericPoint D)) ≠
      pullback.snd i p (incl i p y)) : prime 0 y = 0 := by
  let j := pullback.snd i p
  let r := j ∘ incl i p
  have ran (t : E) (ht : p t = i (genericPoint D)) : ∃ z : fiber i p, r z = t := by
    have hr : t ∈ Set.range j := by unfold j; rw [Scheme.Pullback.range_snd]; exact ⟨_,ht.symm⟩
    obtain ⟨v,rfl⟩ := hr
    have hv : v ∈ Set.range (incl i p) := by
      apply (mem_range_iff i p v).mpr
      apply i.isEmbedding.injective
      rw [← Scheme.Hom.comp_apply,pullback.condition,Scheme.Hom.comp_apply]
      exact ht
    obtain ⟨z,rfl⟩ := hv
    exact ⟨z,rfl⟩
  obtain ⟨z,hz⟩ := ran _ (projection p (i (genericPoint D)))
  have eq : p (r y) = i (genericPoint D) := by
    change p (pullback.snd i p (incl i p y)) = _
    rw [← Scheme.Hom.comp_apply,← pullback.condition,Scheme.Hom.comp_apply,
      (mem_range_iff i p _).mp (Set.mem_range_self y)]
  have lt : r y < r z := by
    rw [hz]
    have a := (le_lift p _ _).mpr eq.le
    exact ⟨a,fun b => e (Specializes.antisymm a b).eq⟩
  have lt' : y < z := by
    have h := j.isEmbedding.toIsInducing.comp (incl i p).isEmbedding.toIsInducing
    exact (and_congr h.specializes_iff (not_congr h.specializes_iff)).mp lt
  obtain ⟨n,⟨iso⟩⟩ := aff D.functionField (eta D ≫ i)
  have hlt : iso.hom y < iso.hom z :=
    (and_congr iso.hom.isEmbedding.toIsInducing.specializes_iff
      (not_congr iso.hom.isEmbedding.toIsInducing.specializes_iff)).mpr lt'
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (finite_height _ (iso.hom y))
  have pos := (Order.coheight_ne_zero.mpr (fun h => hlt.not_ge (h hlt.le)))
  rw [← hk] at pos
  rw [← openChow_prime iso.hom,positiveZero_affine _ _ k (Nat.pos_of_ne_zero (by intro he; simp [he] at pos)) _ hk.symm,map_zero]

variable [AlgebraicGeometry.IsNoetherian E] [AlgebraicGeometry.IsNoetherian X]

/-- 素サイクルの全てがファイバーの一般点で生成される。 -/
theorem of_fiber_primes (aff : AffineFibers p) (N : AddSubgroup (CH E 0))
    (full : ∀ x, prime 0 (liftPoint p x) ∈ N) (t : E) : prime 0 t ∈ N := by
  let supp : E → Closeds X := fun y => Closeds.closure {p y}
  induction t using (InvImage.wf supp wellFounded_lt).induction with
  | h t ih =>
    by_cases he : liftPoint p (p t) = t
    · simpa only [he] using full (p t)
    obtain ⟨D,i,hD,hi,hx⟩ := H4.LM.existsIntegralClosure (p t)
    let j := pullback.snd i p
    have : AlgebraicGeometry.IsNoetherian (total i p) := by
      have := LocallyOfFiniteType.isLocallyNoetherian j
      have := QuasiCompact.compactSpace_of_compactSpace j
      exact ⟨⟩
    have hr : t ∈ Set.range j := by
      unfold j; rw [Scheme.Pullback.range_snd]; exact ⟨_,hx⟩
    obtain ⟨v,hv⟩ := hr
    have hgen : pullback.fst i p v = genericPoint D := by
      apply i.isEmbedding.injective
      rw [← Scheme.Hom.comp_apply,pullback.condition,Scheme.Hom.comp_apply,hx]
      exact congrArg p hv
    obtain ⟨y,rfl⟩ := (mem_range_iff i p v).mpr hgen
    have z0 := fiber_zero p aff i y (by rw [hx,show pullback.snd i p _ = t from hv]; exact he)
    have h0 : cl 0 (restrict i p (Finsupp.single (incl i p y) 1)) = cl 0 (restrict i p 0) := by
      rw [map_zero,map_zero]
      have es : restrict i p (Finsupp.single (incl i p y) 1) = Finsupp.single y (1:ℤ) := by
        exact onOpen_single (incl i p) y 1
      rw [es]; exact z0
    obtain ⟨z,ez,hz⟩ := lift_relation i p 0 _ _ h0
    rw [map_zero,zero_add] at ez
    have eq : prime 0 t = closedPush j 0 (cl 0 z) := by
      rw [← ez,← hv]
      exact (closedPush_single j 0 _ _).symm
    rw [eq]
    change cl 0 z ∈ N.comap (closedPush j 0)
    refine of_primes _ _ fun a ha => ?_
    change closedPush j 0 (QuotientAddGroup.mk (Finsupp.single a 1)) ∈ N
    rw [closedPush_single]
    apply ih (j a)
    have sl : p (j a) < p t := by
      change p (pullback.snd i p a) < _
      rw [← Scheme.Hom.comp_apply,← pullback.condition,Scheme.Hom.comp_apply,← hx]
      exact (closed_lt_iff i).mpr (strict_generic (hz _ ha))
    exact lt_of_le_not_ge (specializes_iff_closure_subset.mp sl.le)
      (fun h => sl.not_ge (specializes_iff_closure_subset.mpr h))


variable [IsIntegral X] (a : FiberConditions p) (g : Graded E)

omit [AlgebraicGeometry.IsNoetherian X] [IsIntegral X] in
theorem pull_prime (x : X) : pullCH p a 0 (prime 0 x) = prime 0 (liftPoint p x) := by
  change cl 0 (H4.LM.BaseChange.pullCycle p (Finsupp.single x 1)) = _
  rw [pull_eq]
  change cl 0 (Finsupp.mapDomain _ _) = _
  rw [Finsupp.mapDomain_single]; rfl

include g in
omit [AlgebraicGeometry.IsNoetherian X] in
theorem pull_graded {d : ℕ} {x : CH X 0} (hx : x ∈ degree X 0 d) :
    pullCH p a 0 x ∈ degree E 0 d := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨H4.LM.BaseChange.pullCycle p z,?_,rfl⟩
  intro t ht
  have he := H4.Generic.Cycles.Flag.support p z t ht
  rw [coeff _ _ _ he] at ht
  exact (congrArg Order.coheight he).symm.trans (lift_dim _ a g (hz _ ht))

include g in
theorem pull_onto (aff : AffineFibers p) {d : ℕ} {y : CH E 0} (hy : y ∈ degree E 0 d) :
    ∃ x ∈ degree X 0 d, pullCH p a 0 x = y := by
  let f := projectCH (uniform_of_dimension_formula g) 0 d
  let N := ((degree X 0 d).map (pullCH p a 0)).comap f
  have all (x : X) : prime 0 (liftPoint p x) ∈ N := by
    obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (finite_height X x)
    have ht := lift_dim p a g hn.symm
    rw [AddSubgroup.mem_comap]
    by_cases h : n = d
    · subst n
      exact ⟨prime 0 x,⟨_,single_hom hn.symm,rfl⟩,
        (pull_prime p a x).trans (projectCH_fix _ ⟨_,single_hom ht,rfl⟩).symm⟩
    · have hz : f (prime 0 (liftPoint p x)) = 0 := by
        change cl 0 (part d (Finsupp.single (liftPoint p x) 1)) = 0
        have e : part d (Finsupp.single (liftPoint p x) (1:ℤ)) = 0 := by
          ext z
          by_cases he : z = liftPoint p x
          · subst z; simp [part_apply,ht,h]
          · simp [part_apply,Finsupp.single_eq_of_ne he]
        rw [e,map_zero]
      rw [hz]; exact AddSubgroup.zero_mem _
  have h : y ∈ N := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact of_primes _ _ (fun t _ => of_fiber_primes p aff N all t)
  change f y ∈ (degree X 0 d).map (pullCH p a 0) at h
  rw [show f y = y from projectCH_fix _ hy] at h
  exact h

/-- 幾何学的に被約な場合、ホモトピー不変性のうち必要な入力は単射性だけ。 -/
def affinePull [GeometricallyReduced p] (aff : AffineFibers p) (gr : Graded E)
    (inj : Function.Injective (pullCH p (conditions_of_geometricallyReduced p) 0)) :
    Pull X E where
  hom := pullCH p (conditions_of_geometricallyReduced p) 0
  inj := inj
  graded := pull_graded p _ gr
  onto := pull_onto p _ gr aff

#print axioms pull_onto
#print axioms affinePull
end H4.Generic.Cycles.Frame
end
